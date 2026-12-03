module Pulse.Lib.CSharp.Dispatch

// R9.9/R9.26. The shape every hierarchy's vtable and object record share. A class
// declares its slots as a record parameterized by the representation type and its
// invariant; the vtable pairs that record with the two, and the object record pairs a
// vtable with a value of its representation type.
//
// The slots are parameters, not fields, so that a slot may mention the object record
// of its own hierarchy: a virtual method returning the base type promises the caller
// an object whose table is one of these. Such an occurrence is not strictly positive,
// and F* admits it only behind a `Dv` arrow, which is why such a slot is `stt_div`.

open Pulse.Lib.Pervasives
module Dn = FStar.Dyn

let slots_of (model: Type0) = i: Type0 -> (i -> perm -> model -> slprop) -> Type u#a

noeq type vt (#model: Type0) (slots: slots_of model) = {
  impl: Type0;
  inv: impl -> perm -> model -> slprop;
  tbl: slots impl inv;
}

noeq type obj (#model: Type0) (slots: slots_of model) = {
  pkg: vt slots;
  rep: pkg.impl;
  sub: Dn.dyn;
}

// R9.26. A root's indexed invariant, stated before the root's own definitions exist:
// what a slot returning the base type gives its caller. The root's `inv_at` is this.
//
// Field names are resolved by name in emitted code, which opens this module, so the
// definitions here avoid Pulse's own names.
let root_inv_at (#model: Type0) (#slots: slots_of model) (s: Dn.dyn) (o: erased (obj slots))
    (p: perm) (m: model) : slprop =
  pure (s == Dn.mkdyn (reveal o)) ** (reveal o).pkg.inv (reveal o).rep p m

let root_inv (#model: Type0) (#slots: slots_of model) (s: Dn.dyn) (p: perm) (m: model) : slprop =
  exists* (o: obj slots). root_inv_at s (hide o) p m

// R9.27. What a slot returning the base type is handed besides the receiver: a way to
// make an object of the receiver's own class from a representation, as the C# object
// header names its class. A method that builds an object of its own class reaches its
// own vtable through this, which is the only way it can: the vtable holds the method.
let same_class (#model: Type0) (#slots: slots_of model) (i: Type0) (iv: i -> perm -> model -> slprop) =
  y: i -> o: obj slots { o.pkg.inv o.rep == iv y }

let sibling (#model: Type0) (#slots: slots_of model) (o: obj slots)
    : same_class #model #slots o.pkg.impl o.pkg.inv =
  fun y -> { pkg = o.pkg; rep = y; sub = o.sub }
