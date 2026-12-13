import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMScaleView

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_pc view_sp view_live view_reg view_mem restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Scaled {base : Address} (s t : State) : Prop where
  value : (coeffs t.mem (scaleOutput s).base).values =
    BlsFp2MulFp.reference (coeffs s.mem (scaleInput s).base).bytes
      (readWords s.mem (scaleScalar s).base).bytes
  returns : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : PlatformFrame s t
  outside : ∀ p, ¬(scaleOutput s).Contains p → ¬(Scale.stack s).Contains p → t.mem.cells p = s.mem.cells p

def scaleSteps : Nat :=
  BlsFp2MulFpStandard.ARM64.enter.length + 1 + BlsFpMul.ARM64.stagedCode.length +
    BlsFp2MulFpStandard.ARM64.upperArgs.length + 1 + BlsFpMul.ARM64.stagedCode.length +
    BlsFp2MulFpStandard.ARM64.leave.length

private theorem input_shape (s : State) :
    Scale.memInput s = (coeffs s.mem (scaleInput s).base).bytes := by
  simp [BlsFp2MulFpStandard.ARM64.memInput, BlsFp2MulFpStandard.ARM64.lane,
    BlsFp2MulFpStandard.ARM64.offset, Crypto.HMACSHA256.regionSlice, coeffs, Crypto.BlsFp2Add.Coefficients.bytes]

private theorem value_shape (m : Arm64.Memory) (r : Region) :
    Scale.values m r = (coeffs m r.base).values := by
  simp [BlsFp2MulFpStandard.ARM64.values, BlsFp2MulFpStandard.ARM64.lane,
    BlsFp2MulFpStandard.ARM64.offset, Crypto.HMACSHA256.regionSlice, coeffs,
    Crypto.BlsFp2Add.Coefficients.values]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem scale_serial {base : Address} (c : Scale.Call (multiplyAt base)) :
    ∃ r : Scale.Routes (Scale.clipped c), ∃ out,
      LinkedExecution (imageAt base) c.cpu r.observations out ∧ Scaled (base := base) c.cpu out := by
  obtain ⟨r, serial, out, path, schedule, result, outside, _, _⟩ :=
    Scale.ambient_result c (quietEnvironment (Scale.scope (multiplyAt base) c.cpu))
  have native := quiet_serial schedule result.running
  have eq := linked_unique path native
  have output := result.ethlib
  rw [BlsFp2MulFpStandard.ethlib_agreement _ _
    (by simpa only [BlsFp2MulFpStandard.ARM64.memInput, BlsFpNeg.ofLE_words] using c.canonicalLeft false)
    (by simpa only [BlsFp2MulFpStandard.ARM64.memInput, BlsFpNeg.ofLE_words] using c.canonicalLeft true)
    (by simpa only [BlsFp2MulFpStandard.ARM64.scalarInput, BlsFpNeg.ofLE_words] using c.canonicalRight),
    input_shape, value_shape] at output
  refine ⟨r,out,embed_multiply native,⟨output,result.ret,result.stack,result.running,?_,?_,?_⟩⟩
  · intro i
    have keep : ∀ k : Fin 12, ∃ reg : BitVec 5, savedRegister k.val = .gpr reg ∧
        Crypto.AES128CTR.ARM64.nativeSaved reg.toNat = true := by decide +kernel
    obtain ⟨reg, eq, yes⟩ := keep i
    rw [eq]
    exact result.preserved.regs reg yes
  · exact platform_of_x18 (result.preserved.regs 18#5 (by decide))
      result.preserved.vectors result.preserved.fpsr result.preserved.threadPointer
  · intro p left right
    rw [← eq]
    exact outside p (fun hit => hit.elim right left)

theorem scale_paired {base : Address} (a b : Scale.Call (multiplyAt base))
    (same : Crypto.AES128CTR.ARM64.PublicRegisters BlsFp2MulFpStandard.ARM64.publicEntry a.cpu b.cpu) :
    ∃ outA outB events, events.length = scaleSteps ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ Scaled (base := base) a.cpu outA ∧
      LinkedExecution (imageAt base) b.cpu events outB ∧ Scaled (base := base) b.cpu outB := by
  obtain ⟨ra,outA,runA,rA⟩ := scale_serial a
  obtain ⟨rb,outB,runB,rB⟩ := scale_serial b
  have shared : Crypto.AES128CTR.ARM64.PublicRegisters BlsFp2MulFpStandard.ARM64.publicEntry
      (Scale.clipped a).cpu (Scale.clipped b).cpu := ⟨same.pc, same.stack, same.values⟩
  have sameEvents := Scale.paired_trace ra rb shared
  rw [← sameEvents] at runB
  exact ⟨outA,outB,ra.observations,ra.count,runA,rA,runB,rB⟩

end Crypto.BlsPsi2.ARM64
