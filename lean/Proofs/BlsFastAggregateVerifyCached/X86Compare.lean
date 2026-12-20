import Proofs.BlsFastAggregateVerifyCached.X86Status
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open Crypto.BlsKeyCacheFill (Word compareAt difference)

open X86
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.ChaCha20.X86_64 (execute fromReg)
set_option maxHeartbeats 6000000

def compareStart : List Instr :=
  [leaWord .rcx .r15 8 4,leaWord .rdx .r14 0 3,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]

def compareWord : List Instr :=
  [loadWord .r8 .rcx 0 3,
   ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0)),3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩,
   leaWord .rcx .rcx 8 4,leaWord .rdx .rdx 8 4]
def compareEnd : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 15,2⟩]
def comparison := compareStart ++ compareWord ++ compareWord ++ compareWord ++ compareWord ++
  compareWord ++ compareWord
def compareKey := comparison ++ compareEnd

theorem compare_checked (fast : Bool) : checkFragment fast 410 compareKey = true := by
  cases fast <;> decide +kernel

theorem xor_memory_effect (s : Cpu) (dst base : GPR) (offset : Word) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .xor .q (.reg dst) (.mem (fromReg base offset)), len⟩ s =
      let value := s.regs.get dst ^^^ s.mem.readSize .q (s.regs.get base + offset)
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_xor_reg_op _ _ _ _ live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, Value.writeView_q, BitVec.add_comm]

theorem or_word_effect (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg dst) (.reg src), len⟩ s =
      let value := s.regs.get dst ||| s.regs.get src
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_or_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

structure Compared (s t : Cpu) (lo hi acc pc : Val) : Prop where
  rip : t.rip = pc
  memory : t.mem = s.mem
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  index : t.regs.get .rbp = s.regs.get .rbp
  cache : t.regs.get .r12 = s.regs.get .r12
  stop : t.regs.get .r13 = s.regs.get .r13
  keys : t.regs.get .rbx = s.regs.get .rbx
  key : t.regs.get .r14 = s.regs.get .r14
  entry : t.regs.get .r15 = s.regs.get .r15
  value : t.regs.get .rax = acc
  lhs : t.regs.get .rcx = lo
  rhs : t.regs.get .rdx = hi
  df : t.flags.df = s.flags.df

private theorem zero_rax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]


theorem compare_initial (s : Cpu) (live : s.ms = none) :
    Compared s (execute compareStart s) (s.regs.get .r15+8) (s.regs.get .r14) 0 (s.rip+9) := by
  simp (disch := exact live) only [compareStart,execute,List.foldl_cons,List.foldl_nil,
    lea_word_effect,zero_rax]
  constructor <;> simp (config := {decide := true}) [live,Regs.get_set_ne,Flags.logic,
    Flags.fromResult,BitVec.add_assoc]

theorem compare_next (s : Cpu) (live : s.ms = none) :
    Compared s (execute compareWord s) (s.regs.get .rcx+8) (s.regs.get .rdx+8)
      (s.regs.get .rax ||| (s.mem.readSize .q (s.regs.get .rcx) ^^^ s.mem.readSize .q (s.regs.get .rdx)))
      (s.rip + 17) := by
  simp (disch := exact live) only [compareWord,execute,List.foldl_cons,List.foldl_nil,
    load_word_effect,xor_memory_effect,or_word_effect,lea_word_effect]
  constructor <;> simp (config := {decide := true}) [live,Regs.get_set_ne,Flags.logic,
    Flags.fromResult,BitVec.add_assoc]

#print axioms compare_checked
#print axioms xor_memory_effect
#print axioms or_word_effect
#print axioms compare_initial
#print axioms compare_next

end Crypto.BlsFastAggregateVerifyCached.X86_64
