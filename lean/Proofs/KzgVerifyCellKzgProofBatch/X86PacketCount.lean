import Proofs.KzgVerifyCellKzgProofBatch.X86PacketLaunch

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

def count (s : Cpu) := execute (code .count) s

theorem count_effect (s : Cpu) (live : s.ms = none) :
    let t := count s
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .r15 = s.regs.get .r15 ∧ t.ms = none ∧ t.rip = s.rip + 15#64 ∧
    t.regs.get .r12 = s.regs.get .r15 + 268992#64 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .r15 + 268992#64) 2#64 := by
  simp only [count,code,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live]
  simp (disch := first | exact live | rfl) only [fromReg,store_imm_q]
  simp (config := {decide := true}) [Regs.get_set_ne,live,BitVec.add_assoc]

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
theorem count_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (work : s.regs.get .r15 = t.regs.get .r15) :
    Native.eventsFor (code .count) s = Native.eventsFor (code .count) t := by
  change eventsFor (code .count) s = eventsFor (code .count) t
  simp (disch := first | exact ls | exact lt) only [code,eventsFor,lea_word_effect]
  simp (config := {decide := true}) [observes,Crypto.HMACSHA256.X86_64.localAccesses,leaWord,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,fromReg,pc,work]

#print axioms count_effect
#print axioms count_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
