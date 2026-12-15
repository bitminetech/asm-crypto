import Proofs.KzgBatchInverse.Pass

namespace Crypto.Kzg.BatchInverse
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

/-- Each ISA supplies its own linked execution predicate and register invariants at
    the two loop heads. Both passes use the same input suffix. -/
structure Traversal (State Event : Type) where
  request : Request
  frame : Stack
  mem : State → Arm64.Memory
  path : State → List Event → State → Prop
  front : Nat → State → Prop
  back : Nat → State → Prop
  append : ∀ {s t u a b}, path s a t → path t b u → path s (a ++ b) u

namespace Traversal
variable {State Event : Type} (m : Traversal State Event)

structure Down (i : Nat) (pre : Fr) (xs : List Fr) (s : State) : Prop where
  regs : m.front i s
  pending : Pending m.request (m.mem s) i xs
  product : residue (m.mem s) m.frame.product.base = encodeValue pre

structure Up (i : Nat) (pre x inv : Fr) (s : State) : Prop where
  regs : m.back (i+1) s
  active : i < m.request.count
  prefixValue : residue (m.mem s) (slot m.request.dest i).base = encodeValue pre
  inputValue : residue (m.mem s) (slot m.request.source i).base = encodeValue x
  inverse : residue (m.mem s) m.frame.inverse.base = encodeValue inv

structure Descended (i : Nat) (pre x : Fr) (s t : State) : Prop where
  regs : m.front (i+1) t
  effect : Advance m.request m.frame i pre x (m.mem s) (m.mem t)

structure Ascended (i : Nat) (pre x inv : Fr) (s t : State) : Prop where
  regs : m.back i t
  effect : Retreat m.request m.frame i pre x inv (m.mem s) (m.mem t)

structure Finished (i : Nat) (pre : Fr) (xs : List Fr) (s t : State) : Prop where
  regs : m.back i t
  effect : Swept m.request m.frame i xs pre (m.mem s) (m.mem t)

variable {m} {s t u v : State} {i : Nat} {pre x : Fr} {xs : List Fr}

theorem Descended.next (d : m.Descended i pre x s t) (a : m.request.Valid)
    (h : m.Down i pre (x::xs) s) : m.Down (i+1) (pushed pre x) xs t :=
  ⟨d.regs,d.effect.ready a h.pending,d.effect.product⟩

theorem Finished.resume (body : m.Finished (i+1) (pushed pre x) xs t u)
    (a : m.request.Valid) (h : m.Down i pre (x::xs) s)
    (d : m.Descended i pre x s t) :
    m.Up i pre x (suffix (pushed pre x) xs).2 u := by
  obtain ⟨saved,input⟩ := d.effect.resume a h.pending body.effect
  exact ⟨body.regs,h.pending.next.1,saved,input,body.effect.inverse⟩

theorem Finished.join (body : m.Finished (i+1) (pushed pre x) xs t u)
    (a : m.request.Valid) (h : m.Down i pre (x::xs) s) (d : m.Descended i pre x s t)
    (b : m.Ascended i pre x (suffix (pushed pre x) xs).2 u v) :
    m.Finished i pre (x::xs) s v :=
  ⟨b.regs,Swept.join a h.pending d.effect body.effect b.effect⟩

/-- Obligations proved for each pair of executions. A common trace includes
    the calls and memory accesses, even when the zero case skips both products. -/
structure Steps (l r : Traversal State Event) (down turn up : Nat) : Prop where
  left : l.request.Valid
  right : r.request.Valid
  invert : ∀ {i pre s b}, l.Down i pre [] s → r.Down i pre [] b →
    ∃ t c e, l.path s e t ∧ r.path b e c ∧ e.length ≤ turn ∧
      l.Finished i pre [] s t ∧ r.Finished i pre [] b c
  descend : ∀ {i pre x xs s b}, l.Down i pre (x::xs) s → r.Down i pre (x::xs) b →
    ∃ t c e, l.path s e t ∧ r.path b e c ∧ e.length ≤ down ∧
      l.Descended i pre x s t ∧ r.Descended i pre x b c
  ascend : ∀ {i pre x inv s b}, l.Up i pre x inv s → r.Up i pre x inv b →
    ∃ t c e, l.path s e t ∧ r.path b e c ∧ e.length ≤ up ∧
      l.Ascended i pre x inv s t ∧ r.Ascended i pre x inv b c

theorem Steps.paired {l r : Traversal State Event} {down turn up : Nat}
    (steps : Steps l r down turn up) {b : State}
    (a : l.Down i pre xs s) (d : r.Down i pre xs b) :
    ∃ t c e, l.path s e t ∧ r.path b e c ∧ e.length ≤ xs.length * (down + up) + turn ∧
      l.Finished i pre xs s t ∧ r.Finished i pre xs b c := by
  induction xs generalizing i pre s b with
  | nil => simpa only [List.length_nil,Nat.zero_mul,Nat.zero_add] using steps.invert a d
  | cons x xs ih =>
    obtain ⟨t,c,e,lp,rp,eb,ld,rd⟩ := steps.descend a d
    obtain ⟨u,f,g,lq,rq,gb,lb,rb⟩ := ih (ld.next steps.left a) (rd.next steps.right d)
    obtain ⟨v,h,j,lr,rr,jb,la,ra⟩ := steps.ascend (lb.resume steps.left a ld) (rb.resume steps.right d rd)
    exact ⟨v,h,e++g++j,l.append (l.append lp lq) lr,r.append (r.append rp rq) rr,
      by rw [List.length_append,List.length_append,List.length_cons,Nat.succ_mul];omega,
      lb.join steps.left a ld la,rb.join steps.right d rd ra⟩

end Traversal
end Crypto.Kzg.BatchInverse
