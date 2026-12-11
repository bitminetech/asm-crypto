import Proofs.BlsG1DecodeEqual

set_option maxRecDepth 22000

namespace Crypto.BlsG1Decode

open Crypto.Baseline
open BlsFpNeg (FieldElement)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (G1)
open EthLib.Cryptography.Bls.Exports (decodeG1Export)

private theorem exportStatus (bytes : FieldElement) :
    status bytes = if (decodeG1Export (packBytes bytes)).toOption.isSome then 0 else 10 := by
  rw [status, export_agrees]
  unfold reference
  cases decoded bytes <;> rfl

example (bytes : FieldElement) (point : BlsG1Neg.Point) (ok : reference bytes = some point) :
    (decodeG1Export (packBytes bytes)).toOption =
      some (packBytes (G1.compress (BlsG1Double.decode point))) ∧ BlsG1Neg.Valid point := by
  rw [export_agrees]
  unfold reference at ok
  cases h : decoded bytes with
  | none => simp [h] at ok
  | some p =>
    simp [h] at ok
    subst point
    simp [decode_encode, canonical]

namespace ARM64
open BlsG1Uncompress.ARM64 (inputBytes outputPoint)

example : Stateless.Equal specification.requirements := bls_g1_decode.equal

example {base : Arm64.Address} (c : Call base) (out : Arm64.State) (h : Result c out) :
    out.readReg64 .x0 =
      (if (decodeG1Export (packBytes (inputBytes c.cpu))).toOption.isSome then 0 else 10) ∧
    out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp :=
  ⟨h.status.trans (exportStatus _), h.pc, h.stack⟩

example {base : Arm64.Address} (c : Call base) (out : Arm64.State) (h : Result c out)
    (reject : reference (inputBytes c.cpu) = none) (p : Arm64.Address)
    (owned : (outputPoint c.cpu).Contains p) (outside : ¬ (stack c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) outside (.inl reject)

end ARM64

namespace RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree)
open BlsG1Uncompress.RISCV64 (callerBytes)

example : Stateless.Equal specification.requirements := bls_g1_decode.equal

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out) :
    out.reg 10#5 =
      (if (decodeG1Export (packBytes (callerBytes c.cpu))).toOption.isSome then 0 else 10) ∧
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧
      out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 :=
  ⟨h.status.trans (exportStatus _), h.pc, h.stack, h.gp, h.tp⟩

example {base : Addr} (c : Call base) (out : CPU) (h : specification.result c out)
    (reject : reference (callerBytes c.cpu) = none) (p : Addr)
    (owned : (BlsG1Uncompress.RISCV64.callerOutput c.cpu).Contains p)
    (outside : ¬ (fullStack c.cpu).Contains p) :
    out.mem.cells p = c.cpu.mem.cells p :=
  h.frame p (.inr (.inr owned)) outside (.inl reject)

example {base : Addr} {c : Call base} (env : c.Environment) (events : List (List Access))
    (out : CPU) (h : SailExecution env events out) :
    ∃ final, NativeRun env.schedule 0 c.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final := h

end RISCV64

namespace X86_64
open X86
open BlsG1Uncompress.X86_64 (callerEncoded callerOutput)

example : Stateless.Equal specification.requirements := bls_g1_decode.equal

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out) :
    out.regs.get .rax =
      (if (decodeG1Export (packBytes (callerEncoded c.cpu))).toOption.isSome then 0 else 10) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) :=
  ⟨h.functional.status.trans (exportStatus _), h.functional.abi.stack, h.functional.abi.returnPC⟩

example {base : Val} (c : Caller base) (out : Cpu) (h : specification.result c out)
    (reject : reference (callerEncoded c.cpu) = none) (p : Val)
    (owned : (callerOutput c.cpu).Contains p) :
    out.mem.read p = c.cpu.mem.read p :=
  h.functional.rollback reject p owned

end X86_64

end Crypto.BlsG1Decode
