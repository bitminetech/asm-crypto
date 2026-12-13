import Proofs.BlsPsi2.X86Memory
import Proofs.BlsPsi2.X86Select
import Proofs.BlsPsi.X86ADXFragments
import Proofs.BlsPsi2.Select
import Proofs.BlsG1Add.X86Scan

namespace Crypto.BlsPsi.X86_64.ADX

open X86
open Crypto.BlsPsi2 (selectWord finiteMask select_word)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsPsi2.X86Memory (load store read_step write_step)
open Crypto.BlsPsi2.X86Memory (lea_reg)
open Crypto.BlsG1Add.X86_64 (logicState)

open Crypto.BlsPsi2.X86_64 (xorReg andReg advanceReg xor_effect and_effect)

def selectWordCode : List Instr :=
  [load .rax .rsi 0 3,load .rdx .rdi 0 3,
   xorReg .rdx .rax,andReg .rdx .r13,xorReg .rax .rdx,store .r8 .rax 0 3,
   advanceReg .rsi,advanceReg .rdi,advanceReg .r8]

def decrement : Instr := ⟨.un .dec .d (.reg .rcx),2⟩
def loopBack : Instr := ⟨.jcc .ne (-34#64),2⟩
def selection : List Instr := selectWordCode ++ [decrement,loopBack]

theorem selection_image : checkPacket 552 selection = true := by decide +kernel

structure WordSelected (s out : Cpu) (finite : Bool) : Prop where
  memory : out.mem = s.mem.writeSize .q (s.regs.get .r8)
    (s.mem.readSize .q (if finite then s.regs.get .rdi else s.regs.get .rsi))
  pc : out.rip = s.rip+30#64
  live : out.ms = none
  dst : out.regs.get .r8 = s.regs.get .r8+8#64
  old : out.regs.get .rsi = s.regs.get .rsi+8#64
  src : out.regs.get .rdi = s.regs.get .rdi+8#64
  mask : out.regs.get .r13 = s.regs.get .r13
  cnt : out.regs.get .rcx = s.regs.get .rcx
  stack : out.regs.get .rsp = s.regs.get .rsp
  point : out.regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem select_word_code (s : Cpu) (finite : Bool) (mask : s.regs.get .r13 = finiteMask finite)
    (live : s.ms = none) : WordSelected s (execute selectWordCode s) finite := by
  simp only [selectWordCode,execute,List.foldl_cons,List.foldl_nil]
  rw [read_step _ _ _ _ _ live, read_step] <;> try exact live
  rw [xor_effect _ .rdx .rax] <;> try exact live
  rw [and_effect] <;> try exact live
  rw [xor_effect _ .rax .rdx, write_step] <;> try exact live
  unfold advanceReg
  rw [lea_reg _ .rsi .rsi, lea_reg _ .rdi .rdi, lea_reg _ .r8 .r8] <;> try exact live
  constructor <;> simp (config := {decide := true}) only [logicState,Regs.get_set_same,Regs.get_set_ne,
    live,BitVec.add_zero,BitVec.add_assoc,if_true,if_false]
  · simp only [show (0 : Val) = 0#64 from rfl,BitVec.add_zero,mask]
    rw [BitVec.xor_comm (s.mem.readSize .q (s.regs.get .rdi))]
    change s.mem.writeSize .q (s.regs.get .r8)
      (Crypto.BlsPsi2.selectWord (s.mem.readSize .q (s.regs.get .rsi)) (s.mem.readSize .q (s.regs.get .rdi)) (finiteMask finite)) = _
    rw [select_word]
    cases finite <;> rfl
  all_goals rfl

end Crypto.BlsPsi.X86_64.ADX
