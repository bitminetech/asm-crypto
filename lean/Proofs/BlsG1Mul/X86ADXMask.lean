import Proofs.BlsG1Mul.X86ADXSelectMemory

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (q_trunc)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def maskLow : Instr := ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩
def negate : Instr := ⟨.un .neg .q (.reg .rax), 3⟩
def resetCursor : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
def maskInstructions : List Instr := [maskLow,negate,resetCursor]

theorem mask_image : (prep.drop 47).take 3 = maskInstructions := by decide +kernel

private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs,s.rip,s.mem,s.ms)

private theorem low_view (s : Cpu) (live : s.ms = none) :
    view (step maskLow s) = (s.regs.set .rax (s.regs.get .rax &&& 1#64),s.rip+4#64,s.mem,none) := by
  simp [view,maskLow,step,Cpu.stopped,live,wellFormed2,Operand.isMem,Operand.locked,Op.lockIllegal,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.undefBit,Cpu.setFlags,Cpu.setRip,
    Value.writeView_q,q_trunc]

private theorem negate_view (s : Cpu) (live : s.ms = none) :
    view (step negate s) = (s.regs.set .rax (-(s.regs.get .rax)),s.rip+3#64,s.mem,none) := by
  simp [view,negate,step_neg_reg,Live,live,Operand.locked,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.undefBit,Cpu.setFlags,Cpu.setRip,Value.writeView_q,q_trunc,
    Flags.neg,Flags.subResult]

private theorem reset_view (s : Cpu) (live : s.ms = none) :
    view (step resetCursor s) = (s.regs.set .r8 0#64,s.rip+3#64,s.mem,none) := by
  simp [view,resetCursor,step,Cpu.stopped,live,wellFormed2,Operand.isMem,Operand.locked,
    Op.lockIllegal,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.undefBit,
    Cpu.setFlags,Cpu.setRip,Value.writeView,Value.trunc]

theorem mask_effect (s : Cpu) (live : s.ms = none) :
    let out := execute maskInstructions s
    out.regs.get .rax = (if (s.regs.get .rax).getLsbD 0 then -1#64 else 0#64) ∧
    out.regs.get .r8 = 0#64 ∧ out.mem = s.mem ∧ out.rip = s.rip + 10#64 ∧ out.ms = none ∧
    ∀ r, r ≠ .rax → r ≠ .r8 → out.regs.get r = s.regs.get r := by
  let low := step maskLow s
  let high := step negate low
  let out := step resetCursor high
  have a := low_view s live
  have b := negate_view low (congrArg (fun p => p.2.2.2) a)
  have c := reset_view high (congrArg (fun p => p.2.2.2) b)
  have regs : out.regs = (s.regs.set .rax (-(s.regs.get .rax &&& 1#64))).set .r8 0#64 := by
    have aa : low.regs = _ := congrArg Prod.fst a
    have bb : high.regs = _ := congrArg Prod.fst b
    have cc : out.regs = _ := congrArg Prod.fst c
    rw [cc,bb,aa,Regs.get_set_same,Regs.set_set_same]
  have pct : out.rip = s.rip+10#64 := by
    rw [show out.rip = high.rip+3#64 from congrArg (fun p => p.2.1) c,
      show high.rip = low.rip+3#64 from congrArg (fun p => p.2.1) b,
      show low.rip = s.rip+4#64 from congrArg (fun p => p.2.1) a]
    bv_omega
  have memory : out.mem = s.mem := (congrArg (fun p => p.2.2.1) c).trans
    ((congrArg (fun p => p.2.2.1) b).trans (congrArg (fun p => p.2.2.1) a))
  change out.regs.get .rax = _ ∧ _
  refine ⟨?_,?_,memory,pct,congrArg (fun p => p.2.2.2) c,?_⟩
  · rw [regs]
    simp (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same,
      BitVec.and_one_eq_setWidth_ofBool_getLsbD]
    cases (s.regs.get .rax).getLsbD 0 <;> decide +kernel
  · change out.regs.get .r8 = _
    rw [regs,Regs.get_set_same]
  · intro r a b
    change out.regs.get r = _
    simp [regs,Regs.get_set_ne,Ne.symm a,Ne.symm b]

#print axioms mask_image
#print axioms mask_effect
end Crypto.BlsG1Mul.Standard.X86_64.ADX
