import Proofs.KzgVerifyCellKzgProofBatch.X86PacketSource

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect leaWord lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

def flipArgs (s : Cpu) := execute (code .flip) s

theorem flipArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := flipArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 15#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .r15 + 268704#64 ∧
    t.regs.get .rsi = s.regs.get .r12 + 584#64 := by
  simp only [flipArgs,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [lea_word_effect]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc]

theorem flipArgs_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    Native.eventsFor (code .flip) s = Native.eventsFor (code .flip) t := by
  change Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .flip) s =
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .flip) t
  simp (disch := first | exact ls | exact lt) only [code,Crypto.Kzg.CellChallenge.X86_64.eventsFor,lea_word_effect]
  simp (config := {decide := true}) [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,leaWord,pc]

#print axioms flipArgs_effect
#print axioms flipArgs_trace

def subtractArgs (s : Cpu) := execute (code .subtract) s

theorem subtractArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := subtractArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 23#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .r15 + 268560#64 ∧
    t.regs.get .rsi = s.regs.get .r12 + 584#64 ∧
    t.regs.get .rdx = s.regs.get .r12 + 728#64 := by
  simp only [subtractArgs,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [lea_word_effect]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc]

theorem subtractArgs_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    Native.eventsFor (code .subtract) s = Native.eventsFor (code .subtract) t := by
  change Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .subtract) s =
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .subtract) t
  simp (disch := first | exact ls | exact lt) only [code,Crypto.Kzg.CellChallenge.X86_64.eventsFor,lea_word_effect]
  simp (config := {decide := true}) [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,leaWord,pc]

#print axioms subtractArgs_effect
#print axioms subtractArgs_trace

def sumArgs (s : Cpu) := execute (code .sum) s

theorem sumArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := sumArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 23#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .r12 + 728#64 ∧
    t.regs.get .rsi = s.regs.get .r15 + 268848#64 ∧
    t.regs.get .rdx = s.regs.get .r12 + 440#64 := by
  simp only [sumArgs,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [lea_word_effect]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc]

theorem sumArgs_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    Native.eventsFor (code .sum) s = Native.eventsFor (code .sum) t := by
  change Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .sum) s =
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .sum) t
  simp (disch := first | exact ls | exact lt) only [code,Crypto.Kzg.CellChallenge.X86_64.eventsFor,lea_word_effect]
  simp (config := {decide := true}) [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,leaWord,pc]

#print axioms sumArgs_effect
#print axioms sumArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
