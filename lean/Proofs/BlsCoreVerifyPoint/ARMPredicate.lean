import Proofs.BlsCoreVerifyPoint.ARMSubgroup
import Proofs.BlsCoreVerifyPoint.ARMJump

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

def destination (word : Address) : Nat := if word = 0 then 328 else 92

def testLog (base sp word : Address) : List InstructionObservation :=
  [⟨base + 84#64, base + 88#64, sp, sp, [⟨false, sp + 0#64, 8⟩]⟩,
   ⟨base + 88#64, base + BitVec.ofNat 64 (destination word), sp, sp, []⟩]

theorem Progress.test (p : Entry l msg dst base a) (h : Progress l msg base a s 84)
    {word : Address} (value : (memory s).read64 (stack a).body = word) :
    ∃ u, LinkedExecution (imageAt base) s (testLog base (stack a).body word) u ∧
      Routed l msg base a s u (destination word) := by
  have f := h.effect p
  have align : s.spAligned = true := by
    apply beq_iff_eq.mpr
    rw [h.regs.stack]
    exact BlsG1Double.ARM64.aligned_sub a.sp 112#64 (beq_iff_eq.mp p.aligned) (by decide)
  have read : s.mem.canRead s.sp 8 = true := by
    rw [h.regs.stack];exact f.access.reads _ _ p.test
  have eq : s.mem.read64 s.sp = word := by rw [h.regs.stack];exact value
  have dest : Wrapper.subgroupNext (s.mem.read64 s.sp != 0#64) =
      BitVec.ofNat 64 (destination word) := by
    rw [eq]
    by_cases z : word = 0#64 <;> simp [Wrapper.subgroupNext,destination,z]
  have path := Wrapper.predicate_path (base := base) h.pc h.regs.live (p.image _ f) align read
  have load := Wrapper.predicate_effect s align read
  let u := (runDecoded readTest s).setPC (base + BitVec.ofNat 64 (destination word))
  have after : memory u = memory s := load.memory
  refine ⟨u,?_,⟨⟨⟨load.stack.trans h.regs.stack,?_,?_,?_,?_,?_,load.live.trans h.regs.live⟩,
    rfl,by rw [after];exact h.trail⟩,after⟩⟩
  · dsimp only at path
    rw [dest] at path
    unfold testLog
    rw [← h.pc,← h.regs.stack]
    exact path
  · exact (load.regs .x19 (by decide)).trans h.regs.key
  · exact (load.regs .x20 (by decide)).trans h.regs.message
  · exact (load.regs .x21 (by decide)).trans h.regs.signature
  · exact (load.regs .x22 (by decide)).trans h.regs.work
  · exact (load.regs .x23 (by decide)).trans h.regs.output

#print axioms Progress.test

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
