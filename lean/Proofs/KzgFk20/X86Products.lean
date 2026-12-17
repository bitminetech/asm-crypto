import Proofs.KzgBitReversal.X86Address
import Proofs.Poly1305.X86MacFragments
import Proofs.KzgBatchInverse.X86Step
import Proofs.KzgFk20.X86Operations
import Proofs.KzgFk20.Headers
import Proofs.KzgBlobToKzgCommitment.X86Arguments

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect store_immediate_effect storeImmediate execute_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q)


open Crypto.KzgBitReversal.X86_64 (signed_low_product)
open Crypto.Poly1305.X86_64 (step_add_operand)

def mul_rdi_rdi_144 (s : Cpu) := step ⟨.imulr .q .rdi (.reg .rdi) (some 144#64),7⟩ s
theorem product_rdi_rdi_144 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rdi (.reg .rdi) (some 144#64),7⟩ s =
      {s with regs := s.regs.set .rdi (s.regs.get .rdi * 144#64), rip := s.rip + 7#64, flags := (mul_rdi_rdi_144 s).flags, oracle := (mul_rdi_rdi_144 s).oracle} := by
  simp (config := {decide := true}) [mul_rdi_rdi_144,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

def mul_rsi_r15_144 (s : Cpu) := step ⟨.imulr .q .rsi (.reg .r15) (some 144#64),7⟩ s
theorem product_rsi_r15_144 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rsi (.reg .r15) (some 144#64),7⟩ s =
      {s with regs := s.regs.set .rsi (s.regs.get .r15 * 144#64), rip := s.rip + 7#64, flags := (mul_rsi_r15_144 s).flags, oracle := (mul_rsi_r15_144 s).oracle} := by
  simp (config := {decide := true}) [mul_rsi_r15_144,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

def mul_rdi_r15_144 (s : Cpu) := step ⟨.imulr .q .rdi (.reg .r15) (some 144#64),7⟩ s
theorem product_rdi_r15_144 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rdi (.reg .r15) (some 144#64),7⟩ s =
      {s with regs := s.regs.set .rdi (s.regs.get .r15 * 144#64), rip := s.rip + 7#64, flags := (mul_rdi_r15_144 s).flags, oracle := (mul_rdi_r15_144 s).oracle} := by
  simp (config := {decide := true}) [mul_rdi_r15_144,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

def mul_rsi_r15_48 (s : Cpu) := step ⟨.imulr .q .rsi (.reg .r15) (some 48#64),4⟩ s
theorem product_rsi_r15_48 (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rsi (.reg .r15) (some 48#64),4⟩ s =
      {s with regs := s.regs.set .rsi (s.regs.get .r15 * 48#64), rip := s.rip + 4#64, flags := (mul_rsi_r15_48 s).flags, oracle := (mul_rsi_r15_48 s).oracle} := by
  simp (config := {decide := true}) [mul_rsi_r15_48,step,Cpu.stopped,live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
    signed_low_product,imulrEncodable,Cpu.undefBit,Cpu.setFlags,Cpu.setReg,Cpu.setRip]

def op11 (s : Cpu) := step ⟨.shift .shl .q (.reg .rdx) (.imm8 11#8),4⟩ s
theorem update11 (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rdx) (.imm8 11#8),4⟩ s =
      {s with regs := s.regs.set .rdx (s.regs.get .rdx <<< 11), rip := s.rip + 4#64, flags := (op11 s).flags, oracle := (op11 s).oracle} := by
  simp (config := {decide := true}) [op11,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.subResult,BitVec.zero_sub,Flags.shiftCount,Value.writeView,Value.trunc_q]

def op6 (s : Cpu) := step ⟨.shift .shl .q (.reg .rcx) (.imm8 6#8),4⟩ s
theorem update6 (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rcx) (.imm8 6#8),4⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .rcx <<< 6), rip := s.rip + 4#64, flags := (op6 s).flags, oracle := (op6 s).oracle} := by
  simp (config := {decide := true}) [op6,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.subResult,BitVec.zero_sub,Flags.shiftCount,Value.writeView,Value.trunc_q]

def op5 (s : Cpu) := step ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8),4⟩ s
theorem update5 (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8),4⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .rcx <<< 5), rip := s.rip + 4#64, flags := (op5 s).flags, oracle := (op5 s).oracle} := by
  simp (config := {decide := true}) [op5,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.subResult,BitVec.zero_sub,Flags.shiftCount,Value.writeView,Value.trunc_q]

def op0 (s : Cpu) := step ⟨.un .neg .q (.reg .rcx),3⟩ s
theorem update0 (s : Cpu) (live : s.ms = none) :
    step ⟨.un .neg .q (.reg .rcx),3⟩ s =
      {s with regs := s.regs.set .rcx (-s.regs.get .rcx), rip := s.rip + 3#64, flags := (op0 s).flags, oracle := (op0 s).oracle} := by
  simp (config := {decide := true}) [op0,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.subResult,BitVec.zero_sub,Flags.shiftCount,Value.writeView,Value.trunc_q]

end Crypto.Kzg.Fk20.X86_64
