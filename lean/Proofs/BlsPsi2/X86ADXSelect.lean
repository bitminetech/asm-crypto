import Proofs.X86_64.FieldReplay
import Proofs.BlsPsi2.X86ADXCode
import Proofs.BlsPsi2.Select
import Proofs.BlsPsi2.X86Memory
import Proofs.BlsG1Add.X86Scan

namespace Crypto.BlsPsi2.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsPsi2.X86Memory (load store read_step write_step)
open Crypto.BlsPsi2.X86Memory (lea_reg)
open Crypto.BlsG1Add.X86_64 (logicState)

def xorReg (dst src : GPR) : Instr := ⟨.bin .xor .q (.reg dst) (.reg src),3⟩
def andReg (dst src : GPR) : Instr := ⟨.bin .and .q (.reg dst) (.reg src),3⟩
def advanceReg (r : GPR) : Instr := ⟨.lea .q r (fromReg r 8),4⟩

def selectWordCode : List Instr :=
  [load .rax .rdi 0 3,load .rdx .rsi 0 3,
   xorReg .rdx .rax,andReg .rdx .r12,xorReg .rax .rdx,store .rdi .rax 0 3,
   advanceReg .rsi,advanceReg .rdi]

def decrement : Instr := ⟨.un .dec .d (.reg .rcx),2⟩
def loopBack : Instr := ⟨.jcc .ne (-30#64),2⟩
def selection : List Instr := selectWordCode ++ [decrement,loopBack]

def instructionsAt (off : Nat) (ops : List Instr) : Bool :=
  ((ops.foldl (fun (i, good) op =>
      (i+op.len, good && decide (Crypto.X86_64.FieldReplay.decodeAt decodeChunk x86ShaInstructions i = some op)))
    (off,true)).2)

theorem selection_images : instructionsAt 176 selection = true ∧ instructionsAt 239 selection = true := by
  decide +kernel

theorem xor_effect (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (xorReg d r) s = logicState s d (s.regs.get d ^^^ s.regs.get r) := by
  rw [xorReg, step_xor_reg_reg .q d r live]
  simp [logicState,Value.trunc_q,Value.writeView_q,Cpu.getReg,Oracle.draw]

theorem and_effect (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (andReg d r) s = logicState s d (s.regs.get d &&& s.regs.get r) := by
  simp [andReg,step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,wellFormed2,Operand.isMem,Value.writeView_q,Value.trunc_q,logicState,
    Cpu.undefBit,Cpu.setFlags]

structure WordSelected (s out : Cpu) (finite : Bool) : Prop where
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rdi)
    (s.mem.readSize .q (if finite then s.regs.get .rsi else s.regs.get .rdi))
  pc : out.rip = s.rip+26#64
  live : out.ms = none
  dst : out.regs.get .rdi = s.regs.get .rdi+8#64
  src : out.regs.get .rsi = s.regs.get .rsi+8#64
  mask : out.regs.get .r12 = s.regs.get .r12
  cnt : out.regs.get .rcx = s.regs.get .rcx
  stack : out.regs.get .rsp = s.regs.get .rsp
  point : out.regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem select_word_code (s : Cpu) (finite : Bool) (mask : s.regs.get .r12 = finiteMask finite)
    (live : s.ms = none) : WordSelected s (execute selectWordCode s) finite := by
  simp only [selectWordCode,execute,List.foldl_cons,List.foldl_nil]
  rw [read_step _ _ _ _ _ live, read_step] <;> try exact live
  rw [xor_effect _ .rdx .rax] <;> try exact live
  rw [and_effect] <;> try exact live
  rw [xor_effect _ .rax .rdx, write_step] <;> try exact live
  unfold advanceReg
  rw [lea_reg _ .rsi .rsi, lea_reg _ .rdi .rdi] <;> try exact live
  constructor <;> simp (config := {decide := true}) only [logicState,Regs.get_set_same,Regs.get_set_ne,
    live,BitVec.add_zero,BitVec.add_assoc,if_true,if_false]
  · simp only [show (0 : Val) = 0#64 from rfl,BitVec.add_zero,mask]
    rw [BitVec.xor_comm (s.mem.readSize .q (s.regs.get .rsi))]
    change s.mem.writeSize .q (s.regs.get .rdi)
      (selectWord (s.mem.readSize .q (s.regs.get .rdi)) (s.mem.readSize .q (s.regs.get .rsi)) (finiteMask finite)) = _
    rw [select_word]
    cases finite <;> rfl
  all_goals rfl

end Crypto.BlsPsi2.X86_64.ADX
