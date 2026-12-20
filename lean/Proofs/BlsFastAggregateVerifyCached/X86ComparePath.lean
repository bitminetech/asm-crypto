import Proofs.BlsFastAggregateVerifyCached.X86Compare
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open Crypto.BlsKeyCacheFill (Word compareAt difference)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsXmd.X86_64 (branch)

theorem Compared.stepWord {s t : Cpu} {a b acc pc : Val} (h : Compared s t a b acc pc) :
    Compared s (execute compareWord t) (a+8) (b+8)
      (acc ||| (s.mem.readSize .q a ^^^ s.mem.readSize .q b)) (pc+17) := by
  have k := compare_next t h.live
  rw [h.lhs,h.rhs,h.memory,h.value,h.rip] at k
  exact ⟨k.rip,k.memory.trans h.memory,k.live,k.stack.trans h.stack,k.index.trans h.index,
    k.cache.trans h.cache,k.stop.trans h.stop,k.keys.trans h.keys,k.key.trans h.key,
    k.entry.trans h.entry,k.value,k.lhs,k.rhs,k.df.trans h.df⟩

theorem compare_all (s : Cpu) (live : s.ms = none) :
    Compared s (execute comparison s) (s.regs.get .r15 + 56) (s.regs.get .r14 + 48)
      (compareAt (byteView s.mem) (s.regs.get .r15) (s.regs.get .r14)) (s.rip+111#64) := by
  have comp (x y : List Instr) : execute (x ++ y) s = execute y (execute x s) := by
    simp only [execute,List.foldl_append]
  simp only [comparison,comp]
  have h := (compare_initial s live).stepWord.stepWord.stepWord.stepWord.stepWord.stepWord
  simpa [compareAt,difference,readWords,byteView_read64,BitVec.add_assoc] using h

def keyTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem key_test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = keyTested s := by
  simp [keyTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc_q]



def ended (s : Cpu) :=
  {(keyTested s) with rip := if s.regs.get .rax = 0#64 then s.rip+5#64 else s.rip+20#64}

theorem compare_end (s : Cpu) (live : s.ms = none) (target : canonical (s.rip+20#64) = true) :
    execute compareEnd s = ended s := by
  simp only [compareEnd,execute,List.foldl_cons,List.foldl_nil,key_test _ live]
  rw [branch _ _ _ (by exact live) (by simpa [keyTested,BitVec.add_assoc] using target)]
  simp [ended,keyTested,Flags.logic,Flags.fromResult,Cc.eval,Value.isZero,Value.trunc_q,
    BitVec.add_assoc]

def checkedKey (s : Cpu) := ended (execute comparison s)

theorem checked_pc (s : Cpu) (live : s.ms = none) :
    (checkedKey s).rip = if compareAt (byteView s.mem) (s.regs.get .r15) (s.regs.get .r14) = 0#64
      then s.rip+116#64 else s.rip+131#64 := by
  have z := compare_all s live
  simp only [checkedKey,ended,z.rip,z.value,BitVec.add_assoc]
  split <;> rfl

#print axioms Compared.stepWord
#print axioms compare_all
#print axioms key_test
#print axioms compare_end
#print axioms checked_pc

end Crypto.BlsFastAggregateVerifyCached.X86_64
