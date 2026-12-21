import Proofs.KzgVerifyCellKzgProofBatch.X86ClearSetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

def index (s : Cpu) := execute (code .index) s

theorem index_effect (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (index s) ∧ (index s).rip = s.rip + 9#64 ∧
    Rows.index (index s) = 0 ∧
    (index s).mem = s.mem.writeSize .q (s.regs.get .rsp + 104#64) 0 := by
  simp only [index,code,execute,List.foldl_cons,List.foldl_nil,fromReg,store_imm_q _ _ _ _ _ live]
  simp [Arrays.Keep,Rows.index,Rows.addr,read64_write64]

theorem index_trace (s t : Cpu) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .index) s = Native.eventsFor (code .index) t := by
  simp (config := {decide := true}) [code,Native.eventsFor,Native.data,
    Crypto.Kzg.CellChallenge.X86_64.observes,Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,fromReg,pc,sp]

#print axioms index_effect
#print axioms index_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
