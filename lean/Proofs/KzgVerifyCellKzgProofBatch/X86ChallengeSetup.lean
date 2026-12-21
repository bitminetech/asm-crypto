import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeOps
import Proofs.KzgVerifyCellKzgProofBatch.TranscriptPrepared

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Arrays (Keep)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)

theorem setup_effect (s : Cpu) (live : s.ms = none) :
    let t := execute setup s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 19#64 ∧
    t.regs.get .rdi = s.regs.get .r15 + 274472#64 ∧
    t.regs.get .rsi = s.mem.readSize .q (s.regs.get .rsp + 72#64) ∧
    t.regs.get .rdx = s.regs.get .r15 + 262144#64 := by
  simp (config := {decide := true}) [setup,Keep,lea_word_effect,load_word_effect,live,
    execute,Regs.get_set_ne,BitVec.add_assoc]

#print axioms setup_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
