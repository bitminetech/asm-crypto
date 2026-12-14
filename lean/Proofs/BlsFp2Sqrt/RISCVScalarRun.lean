import Proofs.BlsFp2Sqrt.RISCVPowerCall
import Proofs.BlsFp2Inverse.RISCVMulCertificate

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp2Inverse.RISCV64 (mulCode mul_checked core_grants mul_sail)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (Footprints Inputs SerialResult)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory)

theorem pool_address_mul {base : Addr} {s : CPU} (pc : s.pc = multiplyAt base) :
    BlsFpMul.RISCV64.StandardCall.poolAddress s = (poolArea base).base := by
  unfold BlsFpMul.RISCV64.StandardCall.poolAddress poolArea BlsFpPow.RISCV64.Standard.poolArea
  rw [pc, power_product]

theorem pool_address_add {base : Addr} {s : CPU} (pc : s.pc = additionAt base) :
    s.pc + BitVec.ofNat 64 BlsFpAdd.StandardImage.riscvModulusOffset = (directPool base).base := by
  rw [pc]
  rfl

set_option maxRecDepth 21000 in
theorem multiply_step {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = multiplyAt base) (ctx : Context c s)
    (grants : BlsFpMul.RISCV64.StandardCall.CallGrants s) (foot : Footprints s)
    (reduced : (readLimbs s.mem (s.reg 11)).value < modulus) :
    let out := runDecoded mulCode s
    ∃ result : Words, Native c s (observations mulCode s) out ∧ Context c out ∧
      SerialResult s out result ∧
      result.value = BlsFpMul.referenceValue (readLimbs s.mem (s.reg 10)).value (readLimbs s.mem (s.reg 11)).value := by
  have sameLeft := BlsFpMul.RISCV64.StandardCall.load_limbs_outside s foot.stack (BlsFpMul.RISCV64.StandardCall.leftRegion s)
    foot.left foot.leftSeparate (by change 48 ≤ 48; decide)
  have sameRight := BlsFpMul.RISCV64.StandardCall.load_limbs_outside s foot.stack (BlsFpMul.RISCV64.StandardCall.rightRegion s)
    foot.right foot.rightSeparate (by change 48 ≤ 48; decide)
  have samePool := BlsFpMul.RISCV64.StandardCall.load_limbs_outside s foot.stack (BlsFpMul.RISCV64.StandardCall.constantRegion s)
    foot.constants foot.constantsSeparate (by change 48 ≤ 56; decide)
  have sameInverse := Crypto.Kzg.FrMul.RISCV64.read_outside_stack s foot.stack (BlsFpMul.RISCV64.StandardCall.constantRegion s)
    foot.constants foot.constantsSeparate 48 (by change 48 + 8 ≤ 56; decide)
  have addr := pool_address_mul pc
  have input : Inputs s := by
    refine ⟨?_, ?_, ?_⟩
    · change readLimbs (savedMemory s) (BlsFpMul.RISCV64.StandardCall.poolAddress s) = _
      change readLimbs (savedMemory s) (BlsFpMul.RISCV64.StandardCall.poolAddress s) =
        readLimbs s.mem (BlsFpMul.RISCV64.StandardCall.poolAddress s) at samePool
      rw [samePool, addr]; exact ctx.pool
    · change (savedMemory s).read64 (BlsFpMul.RISCV64.StandardCall.poolAddress s + 48#64) =
        s.mem.read64 (BlsFpMul.RISCV64.StandardCall.poolAddress s + 48#64) at sameInverse
      rw [sameInverse, addr]; exact ctx.inverse
    · change (readLimbs (savedMemory s) (BlsFpMul.RISCV64.StandardCall.rightRegion s).base).value < _
      rw [sameRight]; exact reduced
  obtain ⟨answer, arithmetic⟩ := BlsFpMul.RISCV64.StandardCall.serial_effect s input
  have equivalent : runDecoded mulCode s = Crypto.Poly1305.RISCV64.execute BlsFpMul.RISCV64.StandardCall.stagedCode s := run_core _ _
  have correct : SerialResult s (runDecoded mulCode s) answer := equivalent.symm ▸ arithmetic
  have step : Replay (codeBytes .multiply) (codeBase base .multiply) s
      (observations mulCode s) (runDecoded mulCode s) :=
    fragment_replay mul_checked (by simpa using pc) (ctx.mapped.encoded .multiply) (ctx.mapped.grants c .multiply)
      ((core_grants _ _).mpr (BlsFpMul.RISCV64.StandardCall.call_grants s grants))
  have value := correct.refer
  change answer.value = BlsFpMul.referenceValue (readLimbs (savedMemory s) (BlsFpMul.RISCV64.StandardCall.leftRegion s).base).value
    (readLimbs (savedMemory s) (BlsFpMul.RISCV64.StandardCall.rightRegion s).base).value at value
  rw [sameLeft, sameRight] at value
  exact ⟨answer, .segment (i := .multiply) ctx.mapped ctx.scopePermissions mul_sail step,
    ctx.advance step, correct, value⟩

set_option maxRecDepth 19000 in
theorem addition_step {base : Addr} (c : Invocation base) {s : CPU} (pc : s.pc = additionAt base)
    (ctx : Context c s) (grants : BlsFpAdd.RISCV64.Standard.EntryGrants s)
    (a : (readLimbs s.mem (s.reg 10#5)).value < modulus) (b : (readLimbs s.mem (s.reg 11#5)).value < modulus) :
    let out := runDecoded BlsFpAdd.RISCV64.Standard.fullCode s
    Native c s (observations BlsFpAdd.RISCV64.Standard.fullCode s) out ∧ Context c out ∧
      out.mem = BlsFpNeg.ARM64.writeWords s.mem (s.reg 12#5)
        (BlsFpAdd.addResidues (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5))) ∧
      out.pc = s.reg 1#5 &&& ~~~(1 : Addr) ∧ out.reg 2#5 = s.reg 2#5 := by
  have table : readLimbs s.mem (s.pc + BitVec.ofNat 64 BlsFpAdd.StandardImage.riscvModulusOffset) = BlsFpNeg.modulusWords := by
    rw [pool_address_add pc]; exact ctx.direct_modulus
  obtain ⟨mem, returned, stack, _⟩ := BlsFpAdd.RISCV64.Standard.entry_serial s table a b
  have step : Replay (codeBytes .addition) (codeBase base .addition) s
      (observations BlsFpAdd.RISCV64.Standard.fullCode s) (runDecoded BlsFpAdd.RISCV64.Standard.fullCode s) :=
    fragment_replay BlsFpAdd.RISCV64.Standard.checked_image (by simpa using pc) (ctx.mapped.encoded .addition)
      (ctx.mapped.grants c .addition) (BlsFpAdd.RISCV64.Standard.entry_grants grants)
  exact ⟨.segment (i := .addition) ctx.mapped ctx.scopePermissions BlsFpAdd.RISCV64.Standard.sail_image step,
    ctx.advance step, mem, returned, stack⟩

end Crypto.BlsFp2Sqrt.RISCV64
