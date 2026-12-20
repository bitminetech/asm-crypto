import Proofs.BlsFastAggregateVerifyCached.X86ComparePath
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open Crypto.BlsKeyCacheFill (Word compareAt difference)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.BlsXmd.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (rangeEvents rangeEvents_append localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def wordRows (a b : Val) := [[rd a],[rd b],[],[],[]]

theorem start_events (s : Cpu) (live : s.ms = none) :
    rangeEvents compareStart s = record s.rip compareStart [[],[],[]] := by
  simp (disch := exact live) only [compareStart,rangeEvents,record,lea_word_effect]
  rfl

theorem word_events (s : Cpu) (live : s.ms = none) :
    rangeEvents compareWord s =
      record s.rip compareWord (wordRows (s.regs.get .rcx) (s.regs.get .rdx)) := by
  simp (disch := exact live) only [compareWord,rangeEvents,load_word_effect,xor_memory_effect,or_word_effect,lea_word_effect]
  simp (config := {decide := true}) [wordRows,record,rd,localAccesses,dataAccesses,operandAccess,Ea.addr,
    Ea.offset,loadWord,leaWord,fromReg,Regs.get_set_ne,Size.bytes]

theorem end_events (s : Cpu) (live : s.ms = none) :
    rangeEvents compareEnd s = record s.rip compareEnd [[],[]] := by
  simp only [compareEnd,rangeEvents,record,key_test _ live]
  rfl

def compareRows (a b : Val) :=
  [[],[],[]] ++ wordRows (a+8) b ++ wordRows (a+16) (b+8) ++ wordRows (a+24) (b+16) ++
    wordRows (a+32) (b+24) ++ wordRows (a+40) (b+32) ++ wordRows (a+48) (b+40) ++ [[],[]]

theorem compare_events (s : Cpu) (live : s.ms = none) :
    rangeEvents compareKey s =
      record s.rip compareKey (compareRows (s.regs.get .r15) (s.regs.get .r14)) := by
  have comp (x y : List Instr) : execute (x ++ y) s = execute y (execute x s) := by
    simp only [execute,List.foldl_append]
  have app (x y : List Instr) :
      rangeEvents (x ++ y) s = rangeEvents x s ++ rangeEvents y (execute x s) :=
    rangeEvents_append x y s
  simp only [compareKey,comparison,app,comp,start_events s live]
  have h0 := compare_initial s live
  rw [word_events _ h0.live,h0.rip,h0.lhs,h0.rhs]
  have h1 := h0.stepWord
  rw [word_events _ h1.live,h1.rip,h1.lhs,h1.rhs]
  have h2 := h1.stepWord
  rw [word_events _ h2.live,h2.rip,h2.lhs,h2.rhs]
  have h3 := h2.stepWord
  rw [word_events _ h3.live,h3.rip,h3.lhs,h3.rhs]
  have h4 := h3.stepWord
  rw [word_events _ h4.live,h4.rip,h4.lhs,h4.rhs]
  have h5 := h4.stepWord
  rw [word_events _ h5.live,h5.rip,h5.lhs,h5.rhs]
  have h6 := h5.stepWord

  rw [end_events _ h6.live,h6.rip]
  simp [compareStart,compareWord,compareEnd,compareRows,wordRows,record,loadWord,leaWord,
    BitVec.add_assoc]

#print axioms start_events
#print axioms word_events
#print axioms end_events
#print axioms compare_events

end Crypto.BlsFastAggregateVerifyCached.X86_64
