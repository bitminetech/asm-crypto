import Proofs.BlsFastAggregateVerifyCached.ARMListPair
import Proofs.BlsFastAggregateVerifyCached.ARMSeedPublic
import Proofs.BlsFastAggregateVerifyCached.SumState

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.HMACSHA256 (regionSlice stackRegion)

open Crypto.BlsG1Neg.ARM64 (WordGrants)

def oneAt (base : Address) := base + BitVec.ofInt 64 arm64OneDelta

theorem one_delta (base : Address) : oneAt base = base + 18736#64 := rfl

def initial (a : State) := chosen (checked a)

structure Launch (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop extends Listing l msg dst base a where
  literal : Constant l (stack a) (memory a) (oneAt base)

  x : WordGrants a.mem (oneAt base) (stack a).body 6
  y : WordGrants a.mem (oneAt base) ((stack a).body+48#64) 6
  z : ∀ i : Fin 6, a.mem.canWrite ((stack a).body + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

variable (h : Launch l msg dst base a)
include h

theorem Launch.stack_eq : (initial a).sp = (stack a).body := by
  rw [initial,chosen_stack,h.entry.checked_stack]

theorem Launch.position (fit : l.fits) (more : l.table.indices ≠ []) :
    (initial a).pc = base + 92#64 := by
  have pos := h.entry.choice_pc h.table fit
  rw [if_neg more] at pos
  exact pos

theorem Launch.live : (initial a).status = .Running :=
  (chosen_live _).trans h.entry.checked_live

theorem Launch.room : InitSpace ((initial a).sp) (base + 18736#64) := by
  rw [h.stack_eq,← one_delta]
  have x : (⟨(stack a).body,48⟩ : Region).Valid ∧
      (⟨(stack a).body,48⟩ : Region).Disjoint (fieldRegion (oneAt base)) := by
    simpa only [regionSlice,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      h.literal.window h.entry.inputs 0 48 (by decide)
  have y := h.literal.window h.entry.inputs 48 48 (by decide)
  exact ⟨h.literal.valid,x.1,y.1,fun p hit => x.2 p ⟨hit.2,hit.1⟩,fun p hit => y.2 p ⟨hit.2,hit.1⟩⟩

theorem Launch.post : Frame (stack a) ((staging (checked a)).write64 l.output 0) (memory (initial a)) := by
  rw [← h.entry.cleared]
  exact ⟨.refl _,fun _ _ => rfl⟩

theorem Launch.effect : Effect l (stack a) (memory a) (memory (initial a)) :=
  ((h.entry.before_clear.effect l).trans (h.entry.inputs.clear _)).trans (h.post.effect l)

#print axioms one_delta
#print axioms Launch.stack_eq
#print axioms Launch.position
#print axioms Launch.live
#print axioms Launch.room
#print axioms Launch.post
#print axioms Launch.effect

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
