import Proofs.Poly1305.X86Emit
import Proofs.BlsFpNeg.X86StandardArithmetic
import Proofs.BlsAggregateKeys.X86Setup
import Proofs.BlsAggregateKeys.X86Args
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)


open Crypto.Poly1305.X86_64 (step_add_operand execute_append)
open Crypto.BlsFpNeg.X86_64.Standard (step_sub_operand)

def copyStart : List Instr := [⟨.mov .d (.reg .rcx) (.imm 18),5⟩]
def indexAt (d : Val) : Ea := {base := some .rsp,index := some .rcx,scale := .s8,disp := d}
def transfer : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (indexAt 280)),8⟩,⟨.mov .q (.mem (indexAt (-8))) (.reg .rax),5⟩]
def countBack : List Instr := [⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩,⟨.jcc .ne (-19#64),2⟩]
def repeatWord := transfer ++ countBack

theorem copy_bytes : copyNext = copyStart ++ repeatWord := by decide +kernel

theorem copy_sites : checkFragment 257 copyStart = true ∧ checkFragment 262 repeatWord = true := by
  decide +kernel

theorem vector_start (s : Cpu) (live : s.ms = none) :
    let t := execute copyStart s
    t.regs.get .rcx = 18#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ t.mem = s.mem ∧ t.rip = s.rip + 5#64 ∧ t.ms = none := by
  simp only [copyStart,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rcx _ live]
  simp (config := {decide := true}) [Value.writeView,Value.trunc,Regs.get_set_same,
    Regs.get_set_ne,live,Cpu.setReg,Cpu.setRip]

def address (s : Cpu) (d : Val) := s.regs.get .rsp + s.regs.get .rcx * 8#64 + d

theorem word_step (s : Cpu) (live : s.ms = none) :
    let t := execute transfer s
    t.regs.get .rcx = s.regs.get .rcx ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.mem = s.mem.writeSize .q (address s (-8)) (s.mem.readSize .q (address s 280)) ∧
    t.rip = s.rip + 13#64 ∧ t.ms = none := by
  simp only [transfer,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_mem_reg _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [indexAt,address,Cpu.readMem,Cpu.getReg,Ea.addr,Ea.offset,Scale.toVal,
    Value.writeView_q,Value.trunc_q,Regs.get_set_ne,Regs.get_set_same,live,BitVec.add_assoc]

end Crypto.BlsAggregateKeys.X86_64
