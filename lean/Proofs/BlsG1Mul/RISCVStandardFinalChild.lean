import Proofs.BlsG1Mul.RISCVStandardFinalResources
import Proofs.BlsG1Mul.RISCVStandardCanonical

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem final_group_child (entry s : CPU) {p q : G1 Fp}
    (rights : WorkspaceRights s)
    (sp : (s.reg 2#5).toNat % 16 = 0) (ra : (s.reg 1#5).toNat % 2 = 0)
    (first : s.reg 10#5 = s.reg 2#5) (second : s.reg 11#5 = s.reg 21#5)
    (output : s.reg 12#5 = s.reg 9#5)
    (code : AddCode s) (lit : LiteralResources s) (dst : FinalOutputResources s)
    (pc : s.pc = addBase entry.pc)
    (left : pointValue s.mem (s.reg 2#5) = coordinates p)
    (right : pointValue s.mem (s.reg 21#5) = coordinates q) :
    ∃ out events, Crypto.RISCV64.Linked.Replay (imagesAt entry) s events out ∧
      pointValue out.mem (s.reg 9#5) = coordinates (p.add q) ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out ∧ out.reg 10#5 = 0#64 ∧
      (∀ addr, ¬(Crypto.BlsG1Add.Standard.RISCV64.scopeAt s).exclusive addr →
        out.mem.cells addr = s.mem.cells addr) := by
  have canonical : ∀ side i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.Standard.RISCV64.layout s) s.mem side i < modulus := by
    intro side i
    cases side
    · change fieldValue s.mem (s.reg 10#5 + BitVec.ofNat 64 (48 * i.val)) < modulus
      rw [first]
      exact canonical_point_value left i
    · change fieldValue s.mem (s.reg 11#5 + BitVec.ofNat 64 (48 * i.val)) < modulus
      rw [second]
      exact canonical_point_value right i
  let r := final_resources s rights sp ra first second output code lit dst canonical
  let c := Crypto.BlsG1Add.Standard.RISCV64.clipped r
  let sc := Crypto.BlsG1Add.Standard.RISCV64.scopeAt s
  have seen : c.cpu = Crypto.BlsFp6Mul.RISCV64.view sc s := rfl
  have placement : c.cpu.pc = addBase entry.pc := pc
  obtain ⟨out, events, path, trace, result, frame⟩ := add_child_transcript entry s c sc seen placement
  have value := add_value_restored s out (Crypto.BlsFp6Mul.RISCV64.view sc out) c sc seen rfl result
  have caller := result.caller
  have status := result.status
  rw [seen] at caller
  have returned : Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts s out :=
    ⟨by simpa only [Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_register] using caller.pc,
     by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using caller.sp,
     fun i => by simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using caller.saved i⟩
  have statusOut : out.reg 10#5 = 0#64 := by
    simpa only [Crypto.BlsFp6Mul.RISCV64.view_register] using status
  refine ⟨out, events, path, ?_, returned, statusOut, frame⟩
  change pointValue out.mem (s.reg 12#5) =
    Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint s.mem (s.reg 10#5))
      (Crypto.BlsG1Double.readPoint s.mem (s.reg 11#5)) at value
  rw [first, second, output] at value
  simpa only [Crypto.BlsG1Add.reference, (Crypto.BlsG1Mul.decoded_point left).2,
    (Crypto.BlsG1Mul.decoded_point right).2] using value

#print axioms final_group_child
end Crypto.BlsG1Mul.Standard.RISCV64
