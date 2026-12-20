import Proofs.KzgVerifyBlobKzgProof.X86Moves
import Proofs.ChaCha20.X86XorControl

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute below)
open Crypto.Poly1305.X86_64 (step_add_operand)
open Crypto.BlsXmd.X86_64 (rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def capacityBranch : Instr := ⟨.jcc .b 182,6⟩

def compareSize : Instr := ⟨.bin .cmp .q (.mem {base := some .r14}) (.reg .rax),3⟩

def capacity (s : Cpu) := s.mem.readSize .q (s.regs.get .r14)

theorem compare_size (s : Cpu) (live : s.ms = none) :
    step compareSize s =
      {s with flags := Flags.sub .q (capacity s) (s.regs.get .rax) s.flags, rip := s.rip + 3#64} := by
  simp [compareSize, capacity, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]

theorem capacity_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 191#64) = true)
    (amount : s.regs.get .rax = 2097152) :
    step capacityBranch (step compareSize s) =
      {s with
       flags := Flags.sub .q (capacity s) 2097152 s.flags
       rip := s.rip + if (capacity s).toNat < 2097152 then 191#64 else 9#64} := by
  rw [compare_size s live, capacityBranch, step_jcc _ _ (by exact live)
    (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [amount,below,BitVec.add_assoc]
  split <;> simp_all


def scale : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 13),4⟩
def amount : List Instr :=
  [⟨.mov .q (.reg .rax) (.imm 0),7⟩,scale,⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩]
def sized (s : Cpu) := execute amount s

theorem scaled (s : Cpu) (live : s.ms = none) :
    let t := step scale s
    t.regs = s.regs.set .rax (s.regs.get .rax <<< 13) ∧ t.rip = s.rip + 4#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  simp (config := {decide := true}) [scale,step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc_q]


theorem amount_effect (s : Cpu) (live : s.ms = none) :
    (sized s).regs = s.regs.set .rax 2097152 ∧ (sized s).rip = s.rip + 17#64 ∧
    (sized s).mem = s.mem ∧ (sized s).ms = none := by
  let u := step ⟨.mov .q (.reg .rax) (.imm 0),7⟩ s
  have moved : u = {s with regs := s.regs.set .rax 0, rip := s.rip + 7#64} := by
    unfold u
    rw [step_mov_reg_imm _ _ _ live]
    rfl
  obtain ⟨regs,pc,mem,ok⟩ := scaled u (by rw [moved];exact live)
  have finish : sized s = step ⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩ (step scale u) := rfl
  rw [finish,step_add_operand _ _ _ _ ok rfl]
  simp only [Cpu.readOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,regs,pc,mem,ok,BitVec.add_assoc]
  simp [moved,Regs.set_set_same,Poly1305.addWord,live,BitVec.add_assoc]

def firstOps := amount ++ [compareSize,capacityBranch]
def firstCount (s : Cpu) := capacity s

def firstTest (s : Cpu) :=
  {sized s with flags := Flags.sub .q (capacity s) 2097152 (sized s).flags
                rip := s.rip + if (capacity s).toNat < 2097152 then 208#64 else 26#64}

theorem first_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+208#64) = true) :
    X86.run firstOps s = firstTest s := by
  obtain ⟨regs,pc,mem,ok⟩ := amount_effect s live
  change step capacityBranch (step compareSize (sized s)) = _
  rw [capacity_effect _ ok (by rw [pc,BitVec.add_assoc];exact can)
     (by rw [regs,Regs.get_set_same])]
  simp (config := {decide := true}) [firstTest,capacity,regs,mem,pc,Regs.get_set_ne,BitVec.add_assoc]
  split <;> rfl

def firstLog (s : Cpu) := record s.rip firstOps [[],[],[],[rd (s.regs.get .r14)],[]]

theorem first_events (s : Cpu) (live : s.ms = none) :
    rangeEvents firstOps s = firstLog s := by
  simp (config := {decide := true}) [firstLog,firstOps,amount,scale,compareSize,capacityBranch,
    record,rangeEvents,rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,
    step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,
    Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc_q,
    Regs.get_set_ne,BitVec.add_assoc]

#print axioms compare_size
#print axioms capacity_effect
#print axioms scaled
#print axioms amount_effect
#print axioms first_effect
#print axioms first_events

end Crypto.Kzg.VerifyBlobKzgProof.X86_64
