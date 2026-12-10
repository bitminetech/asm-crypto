import Proofs.BlsFp2SignBitStandardEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Crypto.BlsFp2SignBit (reference)
open Crypto.BlsFpCanonical (decode)
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp2)

private theorem ethFp2Sign (low high : FieldElement) (vl : ofLE low < modulus) (vh : ofLE high < modulus) :
    reference low high = BitVec.ofNat 64 (Fp2.signBit ⟨decode low vl, decode high vh⟩).toNat := by
  rw [reference, dif_pos vl, dif_pos vh]

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

example {base} (c : AmbientInvocation base) :
    stackRegion c.cpu = ⟨c.cpu.sp - 432#64, 432⟩ :=
  rfl

example : Crypto.Baseline.Stateless.Equal bls_fp2_sign_bit.requirements :=
  bls_fp2_sign_bit.equal

example {base} (c : AmbientInvocation base) (out : Arm64.State) (h : AmbientResult c out)
    (vl : ofLE (Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem (coefficient c.cpu false).base).bytes < modulus)
    (vh : ofLE (Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem (coefficient c.cpu true).base).bytes < modulus) :
    out.readReg64 .x0 = 0 ∧
    out.mem.read64 (outputRegion c.cpu).base = BitVec.ofNat 64 (Fp2.signBit ⟨decode _ vl, decode _ vh⟩).toNat :=
  ⟨h.statusCode, h.value.trans (ethFp2Sign _ _ vl vh)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State)
    (run : specification.scheduled c env seen out) :
    Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu seen out :=
  run

end Crypto.BlsFp2SignBit.ARM64.StandardCall

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

example {base} (c : AmbientInvocation base) :
    stackRegion c.cpu = ⟨c.cpu.reg 2#5 - 528#64, 528⟩ :=
  rfl

example : Crypto.Baseline.Stateless.Equal bls_fp2_sign_bit.requirements :=
  bls_fp2_sign_bit.equal

example {base} (c : AmbientInvocation base) (out : Crypto.RISCV64.CPU) (h : AmbientResult c out)
    (vl : ofLE (Crypto.BlsFpMul.RISCV64.readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes < modulus)
    (vh : ofLE (Crypto.BlsFpMul.RISCV64.readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes < modulus) :
    out.reg 10#5 = 0 ∧
    out.mem.read64 (outputRegion c.cpu).base = BitVec.ofNat 64 (Fp2.signBit ⟨decode _ vl, decode _ vh⟩).toNat :=
  ⟨h.status, h.word.trans (ethFp2Sign _ _ vl vh)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List (List Crypto.RISCV64.Access)) (out : EndState)
    (run : specification.scheduled c env seen out) :
    Crypto.RISCV64.SailPort.OpSchedule Crypto.RISCV64.SailPort.polyInstruction
      Crypto.Poly1305.RISCV64.Op.width Crypto.Poly1305.RISCV64.Op.step Crypto.Poly1305.RISCV64.Op.accesses
      env.schedule 0 env.reference c.cpu seen out.2 out.1 ∧
    Crypto.RISCV64.SailPort.StateAgrees out.2 out.1 ∧
    Crypto.RISCV64.SailPort.SystemRegistersAgree env.reference out.2 :=
  run

end Crypto.BlsFp2SignBit.RISCV64.StandardCall

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

example {base} (c : AmbientInvocation base) :
    ownedStack c.cpu = ⟨c.cpu.regs.get .rsp - 344#64, 344⟩ ∧
    linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    (∀ p, (linkRegion c.cpu).Contains p → X86.canonical p = true ∧ c.authority.readable p) := by
  have link : linkRegion c.cpu = ⟨stack c.cpu, 8⟩ := by
    simp [linkRegion, wideStack, Crypto.HMACSHA256.regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned : ownedStack c.cpu = ⟨stack c.cpu - 344#64, 344⟩ := by
    simp [ownedStack, wideStack, Crypto.HMACSHA256.regionSlice]
  refine ⟨owned, link, ?_⟩
  intro p h
  apply c.readStack p
  exact Crypto.HMACSHA256.regionSlice_inside (wideStack c.cpu) 344 8 c.stackValid
    (by change 344 + 8 ≤ 352; decide) p h

example : Crypto.Baseline.Stateless.Equal bls_fp2_sign_bit.requirements :=
  bls_fp2_sign_bit.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (vl : ofLE (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes < modulus)
    (vh : ofLE (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes < modulus) :
    out.regs.get .rax = 0 ∧
    out.mem.readSize .q (outputRegion c.cpu).base = BitVec.ofNat 64 (Fp2.signBit ⟨decode _ vl, decode _ vh⟩).toNat :=
  ⟨h.status, h.word.trans (ethFp2Sign _ _ vl vh)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env seen out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu seen out :=
  run

end Crypto.BlsFp2SignBit.X86_64.StandardCall

namespace Crypto.BlsFp2SignBit.X86_64.ADX

example {base} (c : AmbientInvocation base) :
    ownedStack c.cpu = ⟨c.cpu.regs.get .rsp - 344#64, 344⟩ ∧
    linkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    (∀ p, (linkRegion c.cpu).Contains p → X86.canonical p = true ∧ c.authority.readable p) := by
  have link : linkRegion c.cpu = ⟨stack c.cpu, 8⟩ := by
    simp [linkRegion, wideStack, Crypto.HMACSHA256.regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have owned : ownedStack c.cpu = ⟨stack c.cpu - 344#64, 344⟩ := by
    simp [ownedStack, wideStack, Crypto.HMACSHA256.regionSlice]
  refine ⟨owned, link, ?_⟩
  intro p h
  apply c.readStack p
  exact Crypto.HMACSHA256.regionSlice_inside (wideStack c.cpu) 344 8 c.stackValid
    (by change 344 + 8 ≤ 352; decide) p h

example : Crypto.Baseline.Stateless.Equal bls_fp2_sign_bit.requirements :=
  bls_fp2_sign_bit.equal

example {base} (c : AmbientInvocation base) (out : X86.Cpu) (h : AmbientResult c out)
    (vl : ofLE (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes < modulus)
    (vh : ofLE (Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes < modulus) :
    out.regs.get .rax = 0 ∧
    out.mem.readSize .q (outputRegion c.cpu).base = BitVec.ofNat 64 (Fp2.signBit ⟨decode _ vl, decode _ vh⟩).toNat :=
  ⟨h.status, h.word.trans (ethFp2Sign _ _ vl vh)⟩

example {base} (c : AmbientInvocation base) (env : c.Environment)
    (seen : List Crypto.X86_64.Event) (out : X86.Cpu)
    (run : specification.scheduled c env seen out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu seen out :=
  run

end Crypto.BlsFp2SignBit.X86_64.ADX

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2SignBit.ARM64.StandardCall.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.RISCV64.StandardCall.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.X86_64.StandardCall.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.X86_64.ADX.bls_fp2_sign_bit.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
