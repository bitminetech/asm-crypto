import Proofs.BlsFp12Frobenius.ARMNegate
import Proofs.BlsPsi.ARMMulChild
import Proofs.BlsFp2MulStandard.ARMFinish

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFp6Mul (product product_reference)
open Crypto.BlsFp6Mul.ARM64 (packed_coefficients encoded_representation)
open Crypto.ChaCha20.ARM64 (execute)

theorem multiply_arguments (s : Arm64.State) (i : Fin 6)
    (powerIndex : s.readReg64 .x24 = BitVec.ofNat 64 (degree i).val)
    (laneOffset : s.readReg64 .x23 = BitVec.ofNat 64 (96 * i.val)) :
    let out := execute callMultiply (runDecoded readyMultiply s)
    out.readReg64 .x2 = laneAddr (s.readReg64 .x19) i ∧ out.readReg64 .x0 = s.sp ∧
      out.readReg64 .x1 = laneAddr (s.readReg64 .x21) (degree i) ∧
      out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp := by
  have h := prepareMultiply_effect s i powerIndex laneOffset
  dsimp only at h ⊢
  rw [callMultiply, Crypto.Poly1305.ARM64.call_state]
  simp [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

structure ProductEffect (s out : Arm64.State) : Prop where
  value : (readFp2 out.mem (s.readReg64 .x2)).values =
    product (readFp2 s.mem (s.readReg64 .x0)).values (readFp2 s.mem (s.readReg64 .x1)).values
  ret : out.pc = s.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI s out
  frame : ∀ p, ¬(fp2Region (s.readReg64 .x2)).Contains p →
    ¬(BlsFp2MulStandard.ARM64.stackRegion s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 20000 in
theorem multiply_platform :
    BlsFp2MulStandard.ARM64.code.all (Crypto.AES128CTR.ARM64.preservesRegisters platformRegister) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
theorem product_effect {base : Word} (c : BlsFp2MulStandard.ARM64.Invocation (multiplyBase base)) :
    let out := runDecoded BlsFp2MulStandard.ARM64.code c.cpu
    ∃ events, LinkedExecution base c.cpu events out ∧ ProductEffect c.cpu out ∧
      events.length = BlsFp2MulStandard.ARM64.code.length ∧
      Crypto.Poly1305.ARM64.Replay (Image.multiply.program base) c.cpu BlsFp2MulStandard.ARM64.code events out := by
  have effect := Crypto.BlsPsi.ARM64.mul_effect_at c
  obtain ⟨answer, ret, live, abi, frame⟩ := And.intro effect.value (And.intro effect.ret
    (And.intro effect.live (And.intro effect.abi effect.outside)))
  obtain ⟨events, replay⟩ := BlsFp2MulStandard.ARM64.path_of_running c.pc c.codeLoaded live
  have bound : Crypto.Poly1305.ARM64.Replay (Image.multiply.program base) c.cpu BlsFp2MulStandard.ARM64.code events
      (runDecoded BlsFp2MulStandard.ARM64.code c.cpu) := replay
  exact ⟨events, replay_linked bound BlsFp2MulStandard.ARM64.allowedCode multiply_platform, ⟨answer, ret, live, abi, frame⟩, replay.event_count, bound⟩

end Crypto.BlsFp12Frobenius.ARM64
