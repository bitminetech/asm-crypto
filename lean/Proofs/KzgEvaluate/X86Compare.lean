import Proofs.KzgEvaluate.X86Prelude
import Proofs.KzgEvaluate.Difference

namespace Crypto.Kzg.Evaluate.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect loadWord load_word_effect execute_append)
open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def rootAddr (s : Cpu) := (index s <<< 5) + s.regs.get .r13
def unequalBits (s : Cpu) := differences (byteView s.mem) (rootAddr s) (s.regs.get .r12)

def probeStart : List Instr :=
  [loadWord .rsi .rsp 32 5,
   ⟨.shift .shl .q (.reg .rsi) (.imm8 5#8), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r13), 3⟩,
   leaWord .rcx .rsi 0 3, leaWord .rdx .r12 0 4, zeroStatus]

def probe : List Instr :=
  [loadWord .r8 .rcx 0 3,⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx 0)), 3⟩,
   ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩,leaWord .rcx .rcx 8 4,leaWord .rdx .rdx 8 4]

def probeEnd : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,⟨.jcc .ne 79#64,2⟩]

theorem probe_code : compare = probeStart ++ (probe ++ (probe ++ (probe ++ (probe ++ probeEnd)))) := by
  decide +kernel

structure ProbeState (s t : Cpu) (x y bits offset : Val) : Prop where
  stable : ∀ r : GPR, r ≠ .rsi → r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + offset
  live : t.ms = none
  mem : t.mem = s.mem
  left : t.regs.get .rcx = x
  right : t.regs.get .rdx = y
  bitsEq : t.regs.get .rax = bits

theorem first_probe (s : Cpu) (live : s.ms = none) :
    ProbeState s (execute probeStart s) (rootAddr s) (s.regs.get .r12) 0 21 := by
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [probeStart,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_add_reg_reg .q _ _ (by exact live),lea_word_effect _ .rcx .rsi _ _ (by exact live),
    lea_word_effect _ _ _ _ _ (by exact live),zero_status_step _ (by exact live)]
  constructor
  · intro r a b c d e
    simp [Regs.get_set_ne,a,b,c,d,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  all_goals
    simp (config := {decide := true}) [rootAddr,index,counter,Cpu.getReg,Cpu.readMem,Flags.shiftCount,
      Flags.addResult,Value.writeView,Value.trunc,Size.mask,fullMask,live,BitVec.add_assoc,
      Regs.get_set_same,Regs.get_set_ne]

theorem xor_memory_effect (s : Cpu) (dst base : GPR) (offset : Val) (len : Nat) (live : s.ms = none) :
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

theorem run_probe (s : Cpu) (live : s.ms = none) :
    ProbeState s (execute probe s) (s.regs.get .rcx + 8) (s.regs.get .rdx + 8)
      (s.regs.get .rax ||| (s.mem.readSize .q (s.regs.get .rcx) ^^^ s.mem.readSize .q (s.regs.get .rdx))) 17 := by
  simp only [probe,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,xor_memory_effect _ _ _ _ _ (by exact live),
    or_word_effect _ _ _ _ (by exact live),lea_word_effect _ .rcx .rcx _ _ (by exact live),
    lea_word_effect _ _ _ _ _ (by exact live)]
  constructor
  · intro r a b c d e
    simp [Regs.get_set_ne,a,b,c,d,e,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
  all_goals simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,live,BitVec.add_assoc]

theorem ProbeState.next {s t : Cpu} {x y b off : Val} (h : ProbeState s t x y b off) :
    ProbeState s (execute probe t) (x+8) (y+8) (b ||| (s.mem.readSize .q x ^^^ s.mem.readSize .q y)) (off+17) := by
  have p := run_probe t h.live
  exact ⟨fun r a b c d e => (p.stable r a b c d e).trans (h.stable r a b c d e),
    by rw [p.pc,h.pc,BitVec.add_assoc],p.live,p.mem.trans h.mem,by rw [p.left,h.left],
    by rw [p.right,h.right],by rw [p.bitsEq,h.mem,h.left,h.right,h.bitsEq]⟩

end Crypto.Kzg.Evaluate.X86_64
