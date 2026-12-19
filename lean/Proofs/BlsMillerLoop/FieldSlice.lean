import Proofs.BlsMillerLoop.Pool

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)

structure FieldSlice (b : Buffers) (k : Stack) (input : Fin 3 → Region) (output stack : Region)
    (read write : Word → Prop) : Prop extends FieldGrants read write input output stack where
  dest : Within output b.scratch
  stackIn : Within stack k.full
  linkValid : k.returnSlot.Valid
  readLink : ∀ p, k.returnSlot.Contains p → read p
  stackLink : stack.Disjoint k.returnSlot
  outputLink : output.Disjoint k.returnSlot

variable {b : Buffers} {k : Stack} {input : Fin 3 → Region} {output stack : Region}
  {read write : Word → Prop} {len : Nat} {p : Word}

theorem Access.slice (access : Access b k.full read write) (fits : k.fits) (room : len ≤ k.depth)
    (eq : stack = stackRegion k.child len)
    (grants : FieldGrants read write input output stack) (dest : Within output b.scratch) :
    FieldSlice b k input output stack read write := by
  subst stack
  exact ⟨grants,dest,Stack.child_in fits room,Stack.link_valid fits,
    fun p h => access.reads p (.inr (.inr (.inr (Stack.link_in fits p h)))),
    Stack.child_link fits room,dest.disjoint (Stack.link_in fits) (flip access.frame.scratch)⟩

theorem FieldSlice.writes (g : FieldSlice b k input output stack read write)
    (hit : output.Contains p ∨ stack.Contains p) : written b k.full p :=
  hit.elim (fun o => .inr (.inl (g.dest p o))) (fun s => .inr (.inr (.inl (g.stackIn p s))))

theorem FieldSlice.link (g : FieldSlice b k input output stack read write)
    (hit : output.Contains p ∨ stack.Contains p) : ¬k.returnSlot.Contains p :=
  fun h => hit.elim (fun o => g.outputLink p ⟨o,h⟩) (fun s => g.stackLink p ⟨s,h⟩)

theorem FieldSlice.avoidInput (g : FieldSlice b k input output stack read write)
    (hit : output.Contains p ∨ stack.Contains p) (j : Fin 3) : ¬(input j).Contains p :=
  fun h => hit.elim (fun o => g.inputOutput j p ⟨h,o⟩) (fun s => g.inputStack j p ⟨h,s⟩)

theorem Access.squareSlice (a : Access b k.full read write) (fits : k.fits) (room : len ≤ k.depth)
    (eq : stack = stackRegion k.child len) :
    FieldSlice b k (fun _ => b.output) b.squareOut stack read write := by
  apply a.slice fits room eq _ a.frame.buffers.square.2
  exact a.squaring (by rw [eq];exact Stack.child_in fits room)

theorem Access.lineSlice (a : Access b k.full read write) (fits : k.fits) (room : len ≤ k.depth)
    (eq : stack = stackRegion k.child len) :
    FieldSlice b k b.mulIn b.mulOut stack read write := by
  apply a.slice fits room eq _ a.frame.buffers.mul.2
  exact a.multiply (by rw [eq];exact Stack.child_in fits room)

#print axioms Access.slice
#print axioms FieldSlice.writes
#print axioms FieldSlice.link
#print axioms FieldSlice.avoidInput
#print axioms Access.squareSlice
#print axioms Access.lineSlice

end Crypto.BlsMillerLoop
