import Proofs.BlsXmd.X86Operations
import Proofs.Poly1305.X86MacFragments
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Crypto.BlsKeyCacheFill (Word difference difference_zero)
open Crypto.BlsFpNeg.ARM64 (readWords)
open X86
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsXmd.X86_64 (branch)

def compareWord : List Instr :=
  [loadWord .r8 .rcx 0 3,
   ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0)),3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩,
   leaWord .rcx .rcx 8 4,leaWord .rdx .rdx 8 4]

theorem xor_memory_effect (s : Cpu) (dst base : GPR) (offset : Word) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.bin .xor .q (.reg dst) (.mem (fromReg base offset)), len⟩ s =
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
    X86.step ⟨.bin .or .q (.reg dst) (.reg src), len⟩ s =
      let value := s.regs.get dst ||| s.regs.get src
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_or_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

def keyTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem key_test (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = keyTested s := by
  simp [keyTested, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc_q]



def compareStart : List Instr :=
  [leaWord .rcx .rsi 0 3,leaWord .rdx .rdi 0 3,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
def compareEnd : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .e 28,2⟩]
def comparison := compareStart ++ compareWord ++ compareWord ++ compareWord ++ compareWord ++
  compareWord ++ compareWord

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
  current : t.regs.get .rdi = s.regs.get .rdi
  df : t.flags.df = s.flags.df

private theorem zero_rax (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]


theorem compare_initial (s : Cpu) (live : s.ms = none) :
    Compared s (execute compareStart s) (s.regs.get .rsi) (s.regs.get .rdi) 0 (s.rip+8) := by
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

theorem Compared.stepWord {s t : Cpu} {a b acc pc : Val} (h : Compared s t a b acc pc) :
    Compared s (execute compareWord t) (a+8) (b+8)
      (acc ||| (s.mem.readSize .q a ^^^ s.mem.readSize .q b)) (pc+17) := by
  have k := compare_next t h.live
  rw [h.lhs,h.rhs,h.memory,h.value,h.rip] at k
  exact ⟨k.rip,k.memory.trans h.memory,k.live,k.stack.trans h.stack,k.index.trans h.index,
    k.cache.trans h.cache,k.stop.trans h.stop,k.keys.trans h.keys,k.key.trans h.key,
    k.entry.trans h.entry,k.value,k.lhs,k.rhs,k.current.trans h.current,k.df.trans h.df⟩

theorem compare_all (s : Cpu) (live : s.ms = none) :
    Compared s (execute comparison s) (s.regs.get .rsi + 48) (s.regs.get .rdi + 48)
      (difference (readWords (byteView s.mem) (s.regs.get .rsi))
        (readWords (byteView s.mem) (s.regs.get .rdi))) (s.rip+110#64) := by
  have comp (x y : List Instr) : execute (x ++ y) s = execute y (execute x s) := by
    simp only [execute,List.foldl_append]
  simp only [comparison,comp]
  have h := (compare_initial s live).stepWord.stepWord.stepWord.stepWord.stepWord.stepWord
  simpa [difference,readWords,byteView_read64,BitVec.add_assoc] using h

def ended (s : Cpu) :=
  {(keyTested s) with rip := if s.regs.get .rax = 0#64 then s.rip+33#64 else s.rip+5#64}

theorem compare_end (s : Cpu) (live : s.ms = none) (target : canonical (s.rip+33#64) = true) :
    execute compareEnd s = ended s := by
  simp only [compareEnd,execute,List.foldl_cons,List.foldl_nil,key_test _ live]
  rw [branch _ _ _ (by exact live) (by simpa [keyTested,BitVec.add_assoc] using target)]
  simp [ended,keyTested,Flags.logic,Flags.fromResult,Cc.eval,Value.isZero,Value.trunc_q,
    BitVec.add_assoc]

#print axioms compare_initial
#print axioms compare_all
#print axioms compare_end
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
