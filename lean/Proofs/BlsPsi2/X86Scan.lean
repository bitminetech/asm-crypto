import Proofs.BlsPsi2.X86Select
import Proofs.BlsPsi2.X86Wrapper
import Proofs.BlsFp2Sqrt.X86Flags

namespace Crypto.BlsPsi2.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.X86_64 (logicState)

def scanOr : Instr := ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)),3⟩
def scanAdvance : Instr := advanceReg .rcx
def scanPair : List Instr := [scanOr,scanAdvance]
def scanTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩

def maskCode : List Instr := [scanTest,setFinite,negateMask]

theorem scan_exact :
    instructionsAt 116 maskCode = true := by decide +kernel

theorem read_or (s : Cpu) (live : s.ms = none) :
    step scanOr s = logicState s .rax
      (s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rcx)) := by
  simp [scanOr,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,fromReg,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Value.writeView_q,Value.trunc_q,Cpu.undefBit,logicState,Oracle.draw]

structure Scanned (s t : Cpu) : Prop where
  accum : t.regs.get .rax = s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rcx)
  input : t.regs.get .rcx = s.regs.get .rcx+8#64
  next : t.rip = s.rip+7#64
  memory : t.mem = s.mem
  live : t.ms = none
  stable : ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem scan_effect (s : Cpu) (live : s.ms = none) : Scanned s (execute scanPair s) := by
  change Scanned s (step ⟨.lea .q .rcx (fromReg .rcx 8),4⟩ (step scanOr s))
  rw [read_or s live,lea_reg _ _ _ _ _ (by exact live)]
  refine ⟨?_,?_,?_,rfl,live,?_⟩
  · simp (config := {decide := true}) [logicState,Regs.get_set_same,Regs.get_set_ne]
  · simp (config := {decide := true}) [logicState,Regs.get_set_same,Regs.get_set_ne]
  · change s.rip+3#64+4#64 = s.rip+7#64
    rw [BitVec.add_assoc]; rfl
  · intro r a b
    simp only [logicState,Regs.get_set_ne _ _ _ _ (Ne.symm a),Regs.get_set_ne _ _ _ _ (Ne.symm b)]

private theorem test_effect (s : Cpu) (live : s.ms = none) :
    (step scanTest s).flags.zf = (s.regs.get .rax == 0#64) ∧
      (step scanTest s).regs = s.regs ∧ (step scanTest s).ms = none := by
  simp [scanTest,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
    Value.trunc_q,Flags.logic,Flags.fromResult,Value.isZero]

private theorem mask_neg (s : Cpu) (live : s.ms = none) :
    (step negateMask s).regs.get .r12 = -s.regs.get .r12 := by
  simp (config := {decide := true}) [negateMask,step_neg_reg,Live,live,Operand.locked,Cpu.readOperand,
    Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Flags.subResult,BitVec.zero_sub,
    Value.trunc_q,Value.writeView_q]

theorem finite_mask (s : Cpu) (live : s.ms = none) (clear : s.regs.get .r12 = 0#64) :
    (execute maskCode s).regs.get .r12 = finiteMask (s.regs.get .rax != 0) := by
  let tested := step scanTest s
  let marked := step setFinite tested
  have status := test_effect s live
  have reg : tested.regs.get .r12 = 0#64 := by rw [show tested.regs = _ from status.2.1,clear]
  have mark : marked = ((tested.setReg .b .r12 (if Cc.ne.eval tested.flags then 1 else 0)).setRip
      (tested.rip+4#64)) := by exact step_setcc_reg .ne .r12 status.2.2
  have active : marked.ms = none := (congrArg Cpu.ms mark).trans status.2.2
  have lower : marked.regs.get .r12 = if s.regs.get .rax = 0 then 0#64 else 1#64 := by
    rw [mark]
    simp only [Cpu.setRip,Cpu.setReg,Regs.get_set_same,show Cc.ne.eval tested.flags = !tested.flags.zf from rfl,
      show tested.flags.zf = _ from status.1,reg]
    by_cases z : s.regs.get .rax = 0#64 <;> simp [z,Value.writeView,Value.trunc,Size.mask,Size.bits]
  change (step negateMask marked).regs.get .r12 = _
  rw [mask_neg marked active,lower]
  by_cases z : s.regs.get .rax = 0#64 <;> simp [z,finiteMask]
  all_goals rfl

end Crypto.BlsPsi2.X86_64
