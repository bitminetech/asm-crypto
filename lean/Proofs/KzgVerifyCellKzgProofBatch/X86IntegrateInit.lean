import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateTotal

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

def init (s : Cpu) := execute (code .init) s

theorem init_effect (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (init s) ∧ (init s).rip = s.rip + 9#64 ∧
    (init s).mem.readSize .q ((init s).regs.get .rsp + 96#64) = 0 ∧
    (init s).mem = s.mem.writeSize .q (s.regs.get .rsp + 96#64) 0 := by
  simp only [init,code,execute,List.foldl_cons,List.foldl_nil,fromReg,store_imm_q _ _ _ _ _ live]
  simp [Arrays.Keep,read64_write64]

theorem init_trace (s t : Cpu) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .init) s = Native.eventsFor (code .init) t := by
  simp (config := {decide := true}) [code,Native.eventsFor,Native.data,
    Crypto.Kzg.CellChallenge.X86_64.observes,Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,fromReg,pc,sp]

#print axioms init_effect
#print axioms init_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
