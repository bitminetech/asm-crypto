import Proofs.BlsG2MulNegX.ARMFrame
import Proofs.BlsG2Neg.ARM64Callee

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State Instr)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsG2Neg.ARM64 (branch_register)
abbrev keepPlatform : Nat → Bool := fun i => i == 18

abbrev Platform := RegisterFrame keepPlatform

theorem jump_frame (s : State) (offset : Word) : Platform s (runDecoded [.bl offset] s) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro r h
  have eq : r.toNat = 18 := beq_iff_eq.mp h
  have index : r = 18#5 := BitVec.eq_of_toNat_eq eq
  subst r
  rfl

theorem first_frame (s : State) : Platform s (first s) :=
  (decoded_register_frame keepPlatform start s (by decide +kernel)).trans (jump_frame _ _)

theorem second_frame (s : State) : Platform s (second s) :=
  (decoded_register_frame keepPlatform middle s (by decide +kernel)).trans (jump_frame _ _)

theorem finish_frame (s : State) : Platform s (finalState s) :=
  decoded_register_frame keepPlatform finish s (by decide +kernel)

theorem platform_of_reg {s t : State} (h : t.vregs = s.vregs ∧ t.fpsr = s.fpsr ∧
    t.tpidrEl0 = s.tpidrEl0 ∧ t.readReg64 .x18 = s.readReg64 .x18) : Platform s t := by
  refine ⟨?_,h.1,h.2.1,h.2.2.1⟩
  intro r hr
  have eq : r.toNat = 18 := beq_iff_eq.mp hr
  have index : r = 18#5 := BitVec.eq_of_toNat_eq eq
  subst r
  exact h.2.2.2

#print axioms first_frame
end Crypto.BlsG2MulNegX.ARM64
