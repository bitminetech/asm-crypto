import Proofs.KzgProofImpl.X86Latch
import Proofs.KzgBatchInverse.Zero
import Proofs.KzgBatchInverse.X86Test

namespace Crypto.Kzg.ProofImpl.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect loadWord load_word_effect execute_append)
open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def denominator (s : Cpu) := s.regs.get .r13 + (index s <<< 5) + 262144#64
def denBits (s : Cpu) := BatchInverse.combined (byteView s.mem) (denominator s)

def probeStart : List Instr :=
  [loadWord .rax .rsp 0 4,
   ⟨.shift .shl .q (.reg .rax) (.imm8 5#8), 4⟩,
   ⟨.lea .q .rsi {base := some .r13, index := some .rax, scale := .s1, disp := 262144#64, ripRel := false, seg := none, lock := false, ripWf := by decide}, 8⟩,
   leaWord .rcx .rsi 0 3,zeroStatus]

def foldWord : Instr := ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)),3⟩
def probeWord : List Instr := [foldWord,leaWord .rcx .rcx 8 4]
def probeEnd : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,⟨.jcc .ne 48#64,2⟩]

theorem probe_code : probe =
    probeStart ++ (probeWord ++ (probeWord ++ (probeWord ++ (probeWord ++ probeEnd)))) := by
  decide +kernel

structure ProbeState (s t : Cpu) (x bits offset : Val) : Prop where
  stable : ∀ r : GPR, r ≠ .rsi → r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + offset
  live : t.ms = none
  mem : t.mem = s.mem
  left : t.regs.get .rcx = x
  bitsEq : t.regs.get .rax = bits

theorem first_probe (s : Cpu) (live : s.ms = none) :
    ProbeState s (execute probeStart s) (denominator s) 0 21 := by
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [probeStart,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_lea .q .rsi _ (by exact live) rfl,lea_word_effect _ .rcx .rsi _ _ (by exact live),
    zero_status_step _ (by exact live)]
  constructor
  · intro r a b c
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm b,Ne.symm c]
  all_goals
    simp (config := {decide := true}) [denominator,index,counter,Cpu.getReg,Cpu.readMem,Flags.shiftCount,
      Flags.addResult,Value.writeView,Value.trunc,Size.mask,fullMask,live,BitVec.add_assoc,
      Ea.offset,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,fromReg,Ea.addr]

theorem foldWord_effect (s : Cpu) (live : s.ms = none) :
    step foldWord s =
      let v := s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rcx)
      { s with
        regs := s.regs.set .rax v
        flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 3#64 } := by
  rw [foldWord, step_or_reg_op .q .rax false _ live rfl]
  simp [Cpu.getReg,Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,fromReg,Value.trunc_q,Value.writeView_q]

theorem run_probe (s : Cpu) (live : s.ms = none) :
    ProbeState s (execute probeWord s) (s.regs.get .rcx + 8)
      (s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rcx)) 7 := by
  simp only [probeWord,execute,List.foldl_cons,List.foldl_nil]
  rw [foldWord_effect _ live,lea_word_effect _ _ _ _ _ (by exact live)]
  constructor
  · intro r a b c
    simp [Regs.get_set_ne,Ne.symm b,Ne.symm c]
  all_goals simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,live,BitVec.add_assoc]

theorem ProbeState.next {s t : Cpu} {x b off : Val} (h : ProbeState s t x b off) :
    ProbeState s (execute probeWord t) (x+8) (b ||| s.mem.readSize .q x) (off+7) := by
  have p := run_probe t h.live
  exact ⟨fun r a b c => (p.stable r a b c).trans (h.stable r a b c),
    by rw [p.pc,h.pc,BitVec.add_assoc],p.live,p.mem.trans h.mem,by rw [p.left,h.left],
    by rw [p.bitsEq,h.mem,h.left,h.bitsEq]⟩

def inspected (s : Cpu) := execute probe s

theorem test_step (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s =
      let (af, after) := s.undefBit
      (after.setFlags (Flags.logic .q (s.regs.get .rax) af s.flags)).setRip (s.rip + 3#64) := by
  simp [X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg]

theorem probe_end (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 53#64) = true) :
    let u := execute probeEnd s
    u.mem = s.mem ∧ u.regs = s.regs ∧ u.ms = none ∧
    u.rip = s.rip + if s.regs.get .rax = 0#64 then 5#64 else 53#64 := by
  simp only [probeEnd,execute,List.foldl_cons,List.foldl_nil]
  rw [test_step _ live,step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + 48#64) = true
    simpa only [BitVec.add_assoc] using target)]
  simp [Cpu.setRip,Cpu.setFlags,Cpu.undefBit,live,Cc.eval,Flags.logic,Flags.fromResult,
    Value.isZero,Value.trunc_q,BitVec.add_assoc]
  split <;> simp_all

theorem inspect_data (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 102#64) = true) :
    let u := inspected s
    u.mem = s.mem ∧ u.ms = none ∧
    (∀ r : GPR, r ≠ .rsi → r ≠ .rax → r ≠ .rcx → u.regs.get r = s.regs.get r) ∧
    u.rip = s.rip + if denBits s = 0#64 then 54#64 else 102#64 := by
  rw [inspected,probe_code]
  simp only [execute_append]
  have p := (first_probe s live).next.next.next.next
  obtain ⟨mem,regs,ms,pc⟩ := probe_end _ p.live (by rw [p.pc,BitVec.add_assoc];exact target)
  refine ⟨mem.trans p.mem,ms,fun r a b c => ?_,?_⟩
  · rw [regs]
    exact p.stable r a b c
  · rw [pc,p.bitsEq,p.pc]
    simp only [denBits,BatchInverse.combined,byteView_read64,show (0 : Val) = 0#64 from rfl,show (8 : Val) = 8#64 from rfl, BitVec.zero_or,BitVec.add_assoc,BitVec.reduceAdd]
    split <;> rfl

end Crypto.Kzg.ProofImpl.X86_64
