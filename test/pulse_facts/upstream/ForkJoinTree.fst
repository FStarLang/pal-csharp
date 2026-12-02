module ForkJoinTree
// ParamActionTree, generalised. Forked threads have result types and arbitrary
// postconditions, not just `unit` and `emp`. `Par` is fork-join: two threads, then a
// continuation that receives both results and both posts. Only the main tree `m` must
// keep `a` and its post as uniform strictly positive parameters. Threads are a second
// tree that indexes its result type and post, so it may nest freely. `to_thread`
// embeds any Type0 computation, `par` is Pulse's `par` with results, and every step is
// total. The slot knot is still accepted.
module F = FStar.FunctionalExtensionality

assume val heap : Type0
assume val pred : Type u#1
assume val emp : pred
assume val star : pred -> pred -> pred
assume val interp : pred -> heap -> prop
assume val star_assoc (p q r:pred) : Lemma (star (star p q) r == star p (star q r))
assume val star_comm (p q:pred) : Lemma (star p q == star q p)

noeq type action (b:Type0) = {
  pre  : pred;
  post : b -> pred;
  run  : frame:pred -> h:heap{interp (star pre frame) h} -> (x:b & h':heap{interp (star (post x) frame) h'})
}

(* Threads: result type and post are indices, so nesting is unrestricted. *)
noeq type thread : (b:Type0) -> (b -> pred) -> pred -> Type u#1 =
  | TRet : #b:Type0 -> #r:(b -> pred) -> x:b -> thread b r (r x)
  | TAct : #b:Type0 -> #r:(b -> pred) -> #c:Type0 -> f:action c ->
           k:(y:c -> thread b r (f.post y)) -> thread b r f.pre
  | TPar : #b0:Type0 -> #r0:(b0 -> pred) -> #p0:pred -> t0:thread b0 r0 p0 ->
           #b1:Type0 -> #r1:(b1 -> pred) -> #p1:pred -> t1:thread b1 r1 p1 ->
           #b:Type0 -> #r:(b -> pred) -> k:(x0:b0 -> x1:b1 -> thread b r (star (r0 x0) (r1 x1))) ->
           thread b r (star p0 p1)

(* Main tree: a and post are uniform parameters. Par is fork-join over threads
   with results and arbitrary posts; the continuation stays in m. *)
noeq type m ([@@@strictly_positive] a:Type u#a) ([@@@strictly_positive] q:a -> pred) : pred -> Type u#(max 1 a) =
  | Ret : x:a -> m a q (q x)
  | Act : #c:Type0 -> f:action c -> k:(y:c -> m a q (f.post y)) -> m a q f.pre
  | Par : #b0:Type0 -> #r0:(b0 -> pred) -> #p0:pred -> t0:thread b0 r0 p0 ->
          #b1:Type0 -> #r1:(b1 -> pred) -> #p1:pred -> t1:thread b1 r1 p1 ->
          k:(x0:b0 -> x1:b1 -> m a q (star (r0 x0) (r1 x1))) ->
          m a q (star p0 p1)

let rec bind (#a:Type u#a) (#b:Type u#b) (#q:a -> pred) (#r:b -> pred) (#pre:pred)
  (f:m a q pre) (g:(x:a -> m b r (q x))) : Tot (m b r pre) (decreases f)
= match f with
  | Ret x -> g x
  | Act act k -> Act act (fun y -> bind (k y) g)
  | Par t0 t1 k -> Par t0 t1 (fun x0 x1 -> bind (k x0 x1) g)

(* Any Type0 computation can run as a thread *)
let rec to_thread (#b:Type0) (#r:b -> pred) (#pre:pred) (f:m b r pre) : Tot (thread b r pre) (decreases f)
= match f with
  | Ret x -> TRet x
  | Act act k -> TAct act (fun y -> to_thread (k y))
  | Par t0 t1 k -> TPar t0 t1 (fun x0 x1 -> to_thread (k x0 x1))

(* Pulse's par, with results and posts on both sides *)
let par (#b0 #b1:Type0) (#r0:b0 -> pred) (#r1:b1 -> pred) (#p0 #p1:pred)
  (f0:m b0 r0 p0) (f1:m b1 r1 p1)
  : m (b0 & b1) (fun (x0, x1) -> star (r0 x0) (r1 x1)) (star p0 p1)
= Par (to_thread f0) (to_thread f1) (fun x0 x1 -> Ret #(b0 & b1) #(fun (x0, x1) -> star (r0 x0) (r1 x1)) (x0, x1))

(* One step of a thread; `left` picks a side at each TPar *)
noeq type tres (b:Type0) (r:b -> pred) (frame:pred) =
  | TStep : p':pred -> t:thread b r p' -> h:heap{interp (star p' frame) h} -> tres b r frame
  | TDone : x:b -> h:heap{interp (star (r x) frame) h} -> tres b r frame

(* Stepping one side of a fork: the result rebuilds the fork with `rebuild` *)
let on_left (#b0:Type0) (#r0:b0 -> pred) (#p0 #p1 #frame:pred)
  (res:tres b0 r0 (star p1 frame))
  : (p0':pred & t0':thread b0 r0 p0' & h:heap{interp (star (star p0' p1) frame) h})
= match res with
  | TStep p0' t0' h' -> star_assoc p0' p1 frame; (| p0', t0', h' |)
  | TDone x0 h' -> star_assoc (r0 x0) p1 frame; (| r0 x0, TRet #b0 #r0 x0, h' |)

let on_right (#b1:Type0) (#r1:b1 -> pred) (#p0 #p1 #frame:pred)
  (res:tres b1 r1 (star p0 frame))
  : (p1':pred & t1':thread b1 r1 p1' & h:heap{interp (star (star p0 p1') frame) h})
= match res with
  | TStep p1' t1' h' -> star_assoc p1' p0 frame; star_comm p1' p0; (| p1', t1', h' |)
  | TDone x1 h' -> star_assoc (r1 x1) p0 frame; star_comm (r1 x1) p0; (| r1 x1, TRet #b1 #r1 x1, h' |)

let pre_left (p0 p1 frame:pred) (h:heap{interp (star (star p0 p1) frame) h})
  : h:heap{interp (star p0 (star p1 frame)) h} = star_assoc p0 p1 frame; h
let pre_right (p0 p1 frame:pred) (h:heap{interp (star (star p0 p1) frame) h})
  : h:heap{interp (star p1 (star p0 frame)) h} =
  star_comm p0 p1; star_assoc p1 p0 frame; h

let rec tstep (#b:Type0) (#r:b -> pred) (#pre:pred) (left:bool) (t:thread b r pre) (frame:pred)
  (h:heap{interp (star pre frame) h}) : Tot (tres b r frame) (decreases t)
= match t with
  | TRet x -> TDone x h
  | TAct act k -> let (| y, h' |) = act.run frame h in TStep _ (k y) h'
  | TPar #b0 #r0 #p0 t0 #b1 #r1 #p1 t1 k ->
    let go_left () : tres b r frame =
      let (| p0', t0', h' |) = on_left #b0 #r0 #p0 #p1 #frame (tstep left t0 (star p1 frame) (pre_left p0 p1 frame h)) in
      TStep _ (TPar t0' t1 k) h' in
    let go_right () : tres b r frame =
      let (| p1', t1', h' |) = on_right #b1 #r1 #p0 #p1 #frame (tstep left t1 (star p0 frame) (pre_right p0 p1 frame h)) in
      TStep _ (TPar t0 t1' k) h' in
    match t0 with
    | TRet x0 -> (match t1 with | TRet x1 -> TStep _ (k x0 x1) h | _ -> go_right ())
    | _ -> if left || TRet? t1 then go_left () else go_right ()

(* One step of the main tree *)
noeq type mres (a:Type u#a) (q:a -> pred) (frame:pred) =
  | MStep : p':pred -> k:m a q p' -> h:heap{interp (star p' frame) h} -> mres a q frame
  | MDone : x:a -> h:heap{interp (star (q x) frame) h} -> mres a q frame

let step (#a:Type u#a) (#q:a -> pred) (#pre:pred) (left:bool) (f:m a q pre) (frame:pred)
  (h:heap{interp (star pre frame) h}) : mres a q frame
= match f with
  | Ret x -> MDone x h
  | Act act k -> let (| y, h' |) = act.run frame h in MStep _ (k y) h'
  | Par #_ #_ #b0 #r0 #p0 t0 #b1 #r1 #p1 t1 k ->
    let go_left () : mres a q frame =
      let (| p0', t0', h' |) = on_left #b0 #r0 #p0 #p1 #frame (tstep left t0 (star p1 frame) (pre_left p0 p1 frame h)) in
      MStep _ (Par t0' t1 k) h' in
    let go_right () : mres a q frame =
      let (| p1', t1', h' |) = on_right #b1 #r1 #p0 #p1 #frame (tstep left t1 (star p0 frame) (pre_right p0 p1 frame h)) in
      MStep _ (Par t0 t1' k) h' in
    match t0 with
    | TRet x0 -> (match t1 with | TRet x1 -> MStep _ (k x0 x1) h | _ -> go_right ())
    | _ -> if left || TRet? t1 then go_left () else go_right ()

let stt ([@@@strictly_positive] a:Type u#a) (pre:pred) ([@@@strictly_positive] post:a -> pred) =
  m a (F.on_dom a post) pre

noeq type object_of ([@@@strictly_positive] s:(i:Type0) -> (i -> pred) -> Type u#1) =
  | Obj : j:Type0 -> jw:(j -> pred) -> sl:s j jw -> v:j -> object_of s

noeq type slots (i:Type0) (ow:i -> pred) : Type u#1 = {
  view : x:i -> stt (object_of slots) (ow x) (fun r -> match r with | Obj _ jw _ v -> jw v)
}
