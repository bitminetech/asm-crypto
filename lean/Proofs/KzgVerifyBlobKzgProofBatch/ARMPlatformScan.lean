import Proofs.KzgVerifyBlobKzgProofBatch.ARMDispatch
import Proofs.KzgVerifyImpl.ARMFixed

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 60000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement)
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG2Uncompress.ARM64 (keepsPlatform frame_checked Platform)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)

def checked (op : Instr) : Bool :=
  keepsPlatform op || decide (op = .ldrLit .W64 false .x9 18200)

theorem certificate (p : Placement) (placed : p ∈ arm64ShaCalls) :
    (Calls.program p 0#64).code.length = 4 * 402 ∧
    ∀ j : Fin 402,
      ((Crypto.Poly1305.ARM64.decodeAt (Calls.program p) (4 * j.val)).map checked).getD true = true := by
  simp only [arm64ShaCalls,List.mem_cons,List.not_mem_nil,or_false] at placed
  rcases placed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms certificate
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
