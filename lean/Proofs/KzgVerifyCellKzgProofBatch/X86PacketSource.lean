import Proofs.KzgVerifyCellKzgProofBatch.X86PacketCount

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

def firstArgs (s : Cpu) := execute (code .first) s

theorem firstArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := firstArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 15#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .r15 + 268416#64 ∧
    t.regs.get .rdi = s.regs.get .r12 + 8#64 ∧
    t.regs.get .r9 = 0 := by
  simp only [firstArgs,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [lea_word_effect,step_xor_reg_reg]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc,Value.trunc,Value.writeView,Size.mask]

theorem firstArgs_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    Native.eventsFor (code .first) s = Native.eventsFor (code .first) t := by
  change Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .first) s =
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .first) t
  simp (disch := first | exact ls | exact lt) only [code,Crypto.Kzg.CellChallenge.X86_64.eventsFor,lea_word_effect]
  simp (config := {decide := true}) [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,leaWord,operandAccess,pc]

#print axioms firstArgs_effect
#print axioms firstArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
