module ParamActionTree
// A candidate Dv-free PulseCore action tree that keeps Par and makes stt's result type
// and postcondition strictly positive (see stt-strictly-positive.patch). The heap and
// separation-logic laws are abstract, as in PulseCore.Semantics.state.
//
// The trick: a and post are uniform parameters of `m`, and pre is the only index.
// PulseCore's Par forks a thread of a different result type, `raise_t unit`, which
// would make a non-uniform. Here forked threads live in their own result-free tree
// `thread`. That tree ends in emp, as PulseCore's forked threads do. `to_thread`
// converts any `m unit (fun _ -> emp)`, so `fork` loses nothing. bind, fork and a
// one-step scheduler (`left` picks the side of a Par) are total and structurally
// recursive. A run loop needs fuel or a termination argument, which is a separate
// matter. The slot knot from TotalVirtualLendFacts is accepted over this stt.
module F = FStar.FunctionalExtensionality

(* The separation-logic state, abstract here as in PulseCore.Semantics.state *)
assume val heap : Type0
assume val pred : Type u#1
assume val emp : pred
assume val star : pred -> pred -> pred
assume val interp : pred -> heap -> prop
assume val star_assoc (p q r:pred) : Lemma (star (star p q) r == star p (star q r))
assume val star_comm (p q:pred) : Lemma (star p q == star q p)
assume val emp_unit (p:pred) : Lemma (star emp p == p)

(* An atomic action, run under any frame *)
noeq type action (b:Type0) = {
  pre  : pred;
  post : b -> pred;
  run  : frame:pred -> h:heap{interp (star pre frame) h} -> (x:b & h':heap{interp (star (post x) frame) h'})
}

(* Forked threads: no result, end in emp. *)
noeq type thread : pred -> Type u#1 =
  | Done : thread emp
  | TAct : #b:Type0 -> f:action b -> k:(x:b -> thread (f.post x)) -> thread f.pre
  | TPar : #p0:pred -> t0:thread p0 -> #p:pred -> t:thread p -> thread (star p0 p)

(* The main tree: a and post are uniform parameters, pre is the only index. *)
noeq type m ([@@@strictly_positive] a:Type u#a) ([@@@strictly_positive] q:a -> pred) : pred -> Type u#(max 1 a) =
  | Ret : x:a -> m a q (q x)
  | Act : #b:Type0 -> f:action b -> k:(x:b -> m a q (f.post x)) -> m a q f.pre
  | Par : #p0:pred -> t0:thread p0 -> #p:pred -> k:m a q p -> m a q (star p0 p)

let rec bind (#a:Type u#a) (#b:Type u#b) (#q:a -> pred) (#r:b -> pred) (#pre:pred)
  (f:m a q pre) (g:(x:a -> m b r (q x))) : Tot (m b r pre) (decreases f)
= match f with
  | Ret x -> g x
  | Act act k -> Act act (fun y -> bind (k y) g)
  | Par t0 k -> Par t0 (bind k g)

(* A finished unit computation ending in emp becomes a forked thread *)
let rec to_thread (#pre:pred) (f:m unit (fun _ -> emp) pre) : Tot (thread pre) (decreases f)
= match f with
  | Ret _ -> Done
  | Act act k -> TAct act (fun y -> to_thread (k y))
  | Par t0 k -> TPar t0 (to_thread k)

let fork (#a:Type) (#q:a -> pred) (#p0 #p:pred) (t:m unit (fun _ -> emp) p0) (k:m a q p)
  : m a q (star p0 p)
= Par (to_thread t) k

(* One scheduler step of a forked thread *)
noeq type tres (frame:pred) =
  | TStep : p':pred -> t:thread p' -> h:heap{interp (star p' frame) h} -> tres frame
  | TDone : h:heap{interp frame h} -> tres frame

let rec tstep (#pre:pred) (t:thread pre) (frame:pred) (h:heap{interp (star pre frame) h})
  : Tot (tres frame) (decreases t)
= match t with
  | Done -> emp_unit frame; TDone h
  | TAct act k ->
    let (| x, h' |) = act.run frame h in TStep _ (k x) h'
  | TPar #p0 t0 #p t1 ->
    star_assoc p0 p frame;
    (match tstep t0 (star p frame) h with
     | TStep p0' t0' h' -> star_assoc p0' p frame; TStep _ (TPar t0' t1) h'
     | TDone h' -> TStep _ t1 h')

(* One step of the main tree. `left` is the scheduler's choice at a Par. *)
noeq type mres (a:Type u#a) (q:a -> pred) (frame:pred) =
  | MStep : p':pred -> k:m a q p' -> h:heap{interp (star p' frame) h} -> mres a q frame
  | MDone : x:a -> h:heap{interp (star (q x) frame) h} -> mres a q frame

let rec step (#a:Type u#a) (#q:a -> pred) (#pre:pred) (left:bool) (f:m a q pre) (frame:pred)
  (h:heap{interp (star pre frame) h}) : Tot (mres a q frame) (decreases f)
= match f with
  | Ret x -> MDone x h
  | Act act k -> let (| x, h' |) = act.run frame h in MStep _ (k x) h'
  | Par #_ #_ #p0 t0 #p k ->
    star_assoc p0 p frame;
    if left then
      (match tstep t0 (star p frame) h with
       | TStep p0' t0' h' -> star_assoc p0' p frame; MStep _ (Par t0' k) h'
       | TDone h' -> MStep _ k h')
    else begin
      star_comm p0 p; star_assoc p p0 frame; star_comm p0 frame; star_assoc p frame p0;
      star_comm (star p frame) p0;
      match step left k (star p0 frame) h with
      | MStep p' k' h' ->
        star_assoc p' p0 frame; star_comm p' p0; MStep _ (Par t0 k') h'
      | MDone x h' -> star_assoc (q x) p0 frame; star_comm (q x) p0; star_assoc p0 (q x) frame;
        MStep _ (Par t0 (Ret x)) h'
    end

(* stt over the tree, with the annotations from stt-strictly-positive.patch *)
let stt ([@@@strictly_positive] a:Type u#a) (pre:pred) ([@@@strictly_positive] post:a -> pred) =
  m a (F.on_dom a post) pre

(* The virtual-lending knot from TotalVirtualLendFacts *)
noeq type object_of ([@@@strictly_positive] s:(i:Type0) -> (i -> pred) -> Type u#1) =
  | Obj : j:Type0 -> jw:(j -> pred) -> sl:s j jw -> v:j -> object_of s

noeq type slots (i:Type0) (ow:i -> pred) : Type u#1 = {
  view : x:i -> stt (object_of slots) (ow x) (fun r -> match r with | Obj _ jw _ v -> jw v)
}
