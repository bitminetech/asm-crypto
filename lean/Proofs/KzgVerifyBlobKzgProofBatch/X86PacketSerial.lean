import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketFlipSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)



open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.X86_64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)



inductive Serial {base : Address} (c : Invocation base) : Events → Prop where
  | mk {a b d} (path : Path c a b d) : Serial c (a ++ [callEvent c.cpu] ++ b ++ d)

variable {base : Address} {c g : Invocation base} {e l : Events}

theorem Serial.bound (run : Serial c e) : e.length ≤ 217 := by
  cases run with
  | mk h => exact path_bound h

theorem Serial.same (run : Serial c e) (other : Serial g l) (same : SamePublic c g) : e = l := by
  cases run with
  | mk h =>
    cases other with
    | mk k => exact trace_public h k same

structure ReturnedFrame {base : Address} (c : Invocation base) (t : Cpu) : Prop where
  result : Crypto.BlsG2Neg.X86_64.Result c t
  outside : ∀ q, ¬(pointRegion (destination c.cpu)).Contains q → ¬(frameRegion c.cpu).Contains q →
    (byteView t.mem).cells q = (byteView c.cpu.mem).cells q

theorem execute (c : Invocation base) : ∃ e, Serial c e ∧ ReturnedFrame c (complete c.cpu) := by
  have p := prepare_call c
  have r := ready_call c p
  have f := fp2_returned c r
  have k := finish c p r f
  obtain ⟨a,b,d,h⟩ := native_path c p r f k
  refine ⟨_,.mk h,native_result c p r f k h.actual.keeps_platform,?_⟩
  intro q outside frame
  rw [k.memory]
  exact f.preserves_input_cell p r outside frame

#print axioms Serial.bound
#print axioms Serial.same
#print axioms execute
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
