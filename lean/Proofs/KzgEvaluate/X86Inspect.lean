import Proofs.KzgEvaluate.X86Compare
namespace Crypto.Kzg.Evaluate.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect loadWord load_word_effect execute_append)
open Crypto.Kzg.BatchInverse.X86_64 (zeroStatus zero_status_step)
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def inspected (s : Cpu) := execute compare s

theorem test_step (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s =
      let (af, after) := s.undefBit
      (after.setFlags (Flags.logic .q (s.regs.get .rax) af s.flags)).setRip (s.rip + 3#64) := by
  simp [X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg]

theorem probe_end (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 84#64) = true) :
    let u := execute probeEnd s
    u.mem = s.mem ∧ u.regs = s.regs ∧ u.ms = none ∧
    u.rip = s.rip + if s.regs.get .rax = 0#64 then 5#64 else 84#64 := by
  simp only [probeEnd,execute,List.foldl_cons,List.foldl_nil]
  rw [test_step _ live,step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + 79#64) = true
    simpa only [BitVec.add_assoc] using target)]
  simp [Cpu.setRip,Cpu.setFlags,Cpu.undefBit,live,Cc.eval,Flags.logic,Flags.fromResult,
    Value.isZero,Value.trunc_q,BitVec.add_assoc]
  split <;> simp_all

theorem inspect_data (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 173#64) = true) :
    let u := inspected s
    u.mem = s.mem ∧ u.ms = none ∧
    (∀ r : GPR, r ≠ .rsi → r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → u.regs.get r = s.regs.get r) ∧
    u.rip = s.rip + if unequalBits s = 0#64 then 94#64 else 173#64 := by
  rw [inspected,probe_code]
  simp only [execute_append]
  have p := (first_probe s live).next.next.next.next
  obtain ⟨mem,regs,ms,pc⟩ := probe_end _ p.live (by rw [p.pc,BitVec.add_assoc];exact target)
  refine ⟨mem.trans p.mem,ms,fun r a b c d e => ?_,?_⟩
  · rw [regs]
    exact p.stable r a b c d e
  · rw [pc,p.bitsEq,p.pc]
    simp only [unequalBits,differences,byteView_read64,show (0 : Val) = 0#64 from rfl,show (8 : Val) = 8#64 from rfl, BitVec.zero_or,BitVec.add_assoc,BitVec.reduceAdd]
    split <;> rfl

end Crypto.Kzg.Evaluate.X86_64
