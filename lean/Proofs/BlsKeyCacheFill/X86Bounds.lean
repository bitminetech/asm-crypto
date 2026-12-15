import Proofs.BlsKeyCacheFill.X86Capture
import Proofs.BlsKeyCacheFill.Bounds

namespace Crypto.BlsKeyCacheFill.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

theorem bounds_bytes :
    sumGate = [⟨.bin .add .q (.reg .r13) (.mem (fromReg .rdx 0)),3⟩,⟨.jcc .b 5,2⟩] ∧
    compareCount = [⟨.bin .cmp .q (.reg .r13) (.reg .rax),3⟩,⟨.jcc .be 3,2⟩] ∧
    clipEnd = [move .r13 .rax] ∧
    checkEnd = [⟨.bin .cmp .q (.reg .rbp) (.reg .r13),3⟩,⟨.jcc .ae 424,6⟩] := by
  decide +kernel

theorem carry_add (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.add .q x y f) = decide (x + y < x) := by
  simp only [wraps]
  simp [Cc.eval, Flags.add, Flags.addCF, Value.uval, Size.mask, Size.bits]

theorem lower_same (x y : Val) (f : Flags) :
    Cc.be.eval (Flags.sub .q x y f) = decide (x ≤ y) := by
  have mask (v : Val) : Value.uval .q v = v.toNat := by
    simp [Value.uval,Size.mask,Size.bits]
  simp only [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,mask]
  apply Bool.eq_iff_iff.mpr
  have eq : Value.isZero .q (x-y) = (x-y == 0#64) := by
    simp [Value.isZero, Value.trunc, Size.mask, Size.bits] <;>
    bv_kernel
  simp [eq,BitVec.sub_eq_iff_eq_add,BitVec.le_def]
  rw [← BitVec.toNat_inj]
  omega

theorem cmp_effect (s : Cpu) (a b : GPR) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), 3⟩ s =
      {s with flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags, rip := s.rip + 3#64} := by
  simp [step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.isMem]

end Crypto.BlsKeyCacheFill.X86_64
