import Proofs.BlsFastAggregateVerifyCached.RISCVListPair
import Proofs.BlsFastAggregateVerifyCached.RISCVSeedPublic
import Proofs.BlsFastAggregateVerifyCached.RISCVInitWalk
import Proofs.BlsFastAggregateVerifyCached.SumState

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.HMACSHA256 (regionSlice stackRegion)

def oneAt (base : Address) := base + BitVec.ofInt 64 riscvOneDelta

theorem one_delta (base : Address) : oneAt base = base + 16896#64 := rfl

def initial (a : CPU) := chosen (checked a)

structure Launch (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : CPU) : Prop extends Listing l msg dst base a where
  literal : Constant l (stack a) (memory a) (oneAt base)

  read : CanRead a (oneAt base)
  x : CanWrite a ((stack a).body+0#64)
  y : CanWrite a ((stack a).body+48#64)
  z : CanWrite a ((stack a).body+96#64)

variable (h : Launch l msg dst base a)
include h

theorem Launch.stack_eq : (initial a).reg 2#5 = (stack a).body := by
  rw [initial,chosen_stack,h.entry.checked_stack]

theorem Launch.position (fit : l.fits) (more : l.table.indices ≠ []) :
    (initial a).pc = base + 74#64 := by
  have pos := h.entry.choice_pc h.table fit
  rw [if_neg more] at pos
  exact pos

theorem Launch.room : InitSpace ((initial a).reg 2#5) (base + 16896#64) := by
  rw [h.stack_eq,← one_delta]
  have x : (⟨(stack a).body,48⟩ : Region).Valid ∧
      (⟨(stack a).body,48⟩ : Region).Disjoint (fieldRegion (oneAt base)) := by
    simpa only [regionSlice,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      h.literal.window h.entry.inputs 0 48 (by decide)
  have y := h.literal.window h.entry.inputs 48 48 (by decide)
  exact ⟨h.literal.valid,x.1,y.1,x.2,y.2⟩

theorem Launch.post : Frame (stack a) ((staging (checked a)).write64 l.output 0) (memory (initial a)) := by
  rw [← h.entry.cleared]
  exact ⟨.refl _,fun _ _ => rfl⟩

theorem Launch.effect : Effect l (stack a) (memory a) (memory (initial a)) :=
  ((h.entry.before_clear.effect l).trans (h.entry.inputs.clear _)).trans (h.post.effect l)

#print axioms one_delta
#print axioms Launch.stack_eq
#print axioms Launch.position
#print axioms Launch.room
#print axioms Launch.post
#print axioms Launch.effect

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
