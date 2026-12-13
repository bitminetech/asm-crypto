import Proofs.BlsPsi.X86ADXCapture
import Proofs.BlsPsi2.X86Scan

namespace Crypto.BlsPsi.X86_64.ADX

open X86
open Crypto.BlsPsi2 (finiteMask)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsPsi2.X86_64 (scanPair scanTest)

def maskCode : List Instr := [scanTest,setFinite,negateMask]

theorem mask_exact : checkPacket 119 maskCode = true := by decide +kernel

theorem scan_exact (i : Fin 12) : checkPacket (35+7*i.val) scanPair = true := by
  fin_cases i <;> decide +kernel

private theorem test_effect (s : Cpu) (live : s.ms = none) :
    (step scanTest s).flags.zf = (s.regs.get .rax == 0#64) ∧
      (step scanTest s).regs = s.regs ∧ (step scanTest s).ms = none := by
  simp [scanTest,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
    Value.trunc_q,Flags.logic,Flags.fromResult,Value.isZero]

private theorem mask_neg (s : Cpu) (live : s.ms = none) :
    (step negateMask s).regs.get .r13 = -s.regs.get .r13 := by
  simp (config := {decide := true}) [negateMask,step_neg_reg,Live,live,Operand.locked,Cpu.readOperand,
    Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Flags.subResult,BitVec.zero_sub,
    Value.trunc_q,Value.writeView_q]

theorem finite_mask (s : Cpu) (live : s.ms = none) (clear : s.regs.get .r13 = 0#64) :
    (execute maskCode s).regs.get .r13 = finiteMask (s.regs.get .rax != 0) := by
  let tested := step scanTest s
  let marked := step setFinite tested
  have status := test_effect s live
  have reg : tested.regs.get .r13 = 0#64 := by rw [show tested.regs = _ from status.2.1,clear]
  have mark : marked = ((tested.setReg .b .r13 (if Cc.ne.eval tested.flags then 1 else 0)).setRip
      (tested.rip+4#64)) := by exact step_setcc_reg .ne .r13 status.2.2
  have active : marked.ms = none := (congrArg Cpu.ms mark).trans status.2.2
  have lower : marked.regs.get .r13 = if s.regs.get .rax = 0 then 0#64 else 1#64 := by
    rw [mark]
    simp only [Cpu.setRip,Cpu.setReg,Regs.get_set_same,show Cc.ne.eval tested.flags = !tested.flags.zf from rfl,
      show tested.flags.zf = _ from status.1,reg]
    by_cases z : s.regs.get .rax = 0#64 <;> simp [z,Value.writeView,Value.trunc,Size.mask,Size.bits]
  change (step negateMask marked).regs.get .r13 = _
  rw [mask_neg marked active,lower]
  by_cases z : s.regs.get .rax = 0#64 <;> simp [z,finiteMask]
  all_goals rfl

end Crypto.BlsPsi.X86_64.ADX
