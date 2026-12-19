import Proofs.BlsMillerLoop.Stack

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsMiller (Allows)

def Buffers.squareOut (b : Buffers) := record b.work
def Buffers.mulOut (b : Buffers) := record b.temp
def Buffers.mulIn (b : Buffers) (i : Fin 3) := source (inputBase b.f b.work i)

variable {b : Buffers} {stack child : Region} {read write : Word → Prop}

theorem Buffers.Valid.square (h : b.Valid) : b.squareOut.Valid ∧ Within b.squareOut b.scratch := by
  have eq : b.squareOut = regionSlice b.scratch 0 576 := by
    simp only [squareOut,Buffers.scratch,record,regionSlice,BitVec.add_zero]
  have fit : 0 + 576 ≤ b.scratch.bytes := by change 0+576 ≤ 1056;decide
  rw [eq]
  exact ⟨regionSlice_valid _ _ _ h.scratch fit,regionSlice_inside _ _ _ h.scratch fit⟩

theorem Buffers.Valid.mul (h : b.Valid) : b.mulOut.Valid ∧ Within b.mulOut b.scratch :=
  ⟨h.temporary,regionSlice_inside b.scratch 288 576 h.scratch (by change 288+576 ≤ 1056;decide)⟩

theorem Buffers.Valid.inputs (h : b.Valid) (i : Fin 3) :
    (b.mulIn i).Valid ∧ (Within (b.mulIn i) b.output ∨ b.mulIn i = source b.work) := by
  fin_cases i
  · exact ⟨source_valid h.output,.inl (fun _ => source_inside)⟩
  · exact ⟨target_valid h.output,.inl (fun _ => target_inside h.output)⟩
  · exact ⟨h.line,.inr rfl⟩

theorem Buffers.Valid.line_in (h : b.Valid) : Within (source b.work) b.scratch :=
  fun p hit => h.square.2 p (source_inside hit)

theorem Buffers.Valid.separate (h : b.Valid) (i : Fin 3) :
    (b.mulIn i).Disjoint b.mulOut := by
  rcases (h.inputs i).2 with within | eq
  · exact within.disjoint h.mul.2 h.outputScratch
  · rw [eq];exact h.line_temp

theorem Frame.mul_stack (f : Frame b stack) (incl : Within child stack) (i : Fin 3) :
    (b.mulIn i).Disjoint child := by
  rcases (f.buffers.inputs i).2 with within | eq
  · exact within.disjoint incl (flip f.output)
  · rw [eq];exact f.buffers.line_in.disjoint incl (flip f.scratch)

structure FieldGrants (read write : Word → Prop) (input : Fin 3 → Region) (output stack : Region) :
    Prop where
  inputValid : ∀ i, (input i).Valid
  outputValid : output.Valid
  inputStack : ∀ i, (input i).Disjoint stack
  outputStack : output.Disjoint stack
  inputOutput : ∀ i, (input i).Disjoint output
  readInput : ∀ i, Allows read (input i)
  readOutput : Allows read output
  writeOutput : Allows write output
  readStack : Allows read stack
  writeStack : Allows write stack

theorem Access.multiply (g : Access b stack read write) (incl : Within child stack) :
    FieldGrants read write b.mulIn b.mulOut child := by
  have v := g.frame.buffers
  refine ⟨fun i => (v.inputs i).1,v.mul.1,g.frame.mul_stack incl,
    v.mul.2.disjoint incl (flip g.frame.scratch),v.separate,?_,
    fun p h => g.reads p (.inr (.inr (.inl (v.mul.2 p h)))),
    fun p h => g.writes p (.inr (.inl (v.mul.2 p h))),
    fun p h => g.reads p (.inr (.inr (.inr (incl p h)))),
    fun p h => g.writes p (.inr (.inr (.inl (incl p h))))⟩
  intro i p hit
  apply g.reads
  rcases (v.inputs i).2 with within | eq
  · exact .inr (.inl (within p hit))
  · rw [eq] at hit
    exact .inr (.inr (.inl (v.line_in p hit)))

theorem Access.squaring (g : Access b stack read write) (incl : Within child stack) :
    FieldGrants read write (fun _ => b.output) b.squareOut child := by
  have v := g.frame.buffers
  have same : Within b.output b.output := fun _ hit => hit
  exact ⟨fun _ => v.output,v.square.1,fun _ => same.disjoint incl (flip g.frame.output),
    v.square.2.disjoint incl (flip g.frame.scratch),fun _ => same.disjoint v.square.2 v.outputScratch,
    fun _ p h => g.reads p (.inr (.inl h)),
    fun p h => g.reads p (.inr (.inr (.inl (v.square.2 p h)))),
    fun p h => g.writes p (.inr (.inl (v.square.2 p h))),
    fun p h => g.reads p (.inr (.inr (.inr (incl p h)))),
    fun p h => g.writes p (.inr (.inr (.inl (incl p h))))⟩

#print axioms Buffers.Valid.square
#print axioms Buffers.Valid.mul
#print axioms Buffers.Valid.inputs
#print axioms Buffers.Valid.line_in
#print axioms Buffers.Valid.separate
#print axioms Frame.mul_stack
#print axioms Access.multiply
#print axioms Access.squaring

end Crypto.BlsMillerLoop
