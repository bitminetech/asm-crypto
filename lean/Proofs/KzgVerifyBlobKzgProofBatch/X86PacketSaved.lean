import Proofs.KzgVerifyBlobKzgProofBatch.X86CountPlan

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Crypto.Poly1305.X86_64 (lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_q)

theorem held (adx : Bool) (kind : Kind) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Tail.Held s (launch adx kind p base s) := by
  apply PointFront.savedHeld
  cases kind <;> simp only [launch,Calls.entered,execute,ops,Calculate.move,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | decide | rfl) only [move_q,
    lea_word_effect]
  all_goals simp (config := {decide := true}) [Regs.get_set_ne]

#print axioms held
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
