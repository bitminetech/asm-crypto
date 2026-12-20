import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlipSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.RISCV64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

open Crypto.BlsG1Neg.RISCV64 (afterFrame frame_exit after_frame_memory)

inductive Serial {base : Address} (c : Invocation base) : Events → Prop where
  | mk {a b d} (path : Executed c a b d) : Serial c (a ++ b ++ d)

variable {base : Address} {c g : Invocation base} {e l : Events}

theorem Serial.bound (run : Serial c e) : e.length ≤ 359 := by
  cases run with
  | mk h => exact h.bound

theorem Serial.same (run : Serial c e) (other : Serial g l) (same : SamePublic c g) : e = l := by
  cases run with
  | mk h =>
    cases other with
    | mk k => exact same_trace h k same

structure ReturnedFrame {base : Address} (c : Invocation base) (t : CPU) : Prop where
  result : Crypto.BlsG2Neg.RISCV64.Result c t
  outside : ∀ q, ¬(pointRegion (destination c.cpu)).Contains q → ¬(frameRegion c.cpu).Contains q →
    t.mem.cells q = c.cpu.mem.cells q

theorem execute (c : Invocation base) : ∃ e, Serial c e ∧ ReturnedFrame c (complete c.cpu) := by
  have r := ready_call c
  have f := callee_returned c r
  obtain ⟨a,b,d,h⟩ := native_path c r f
  refine ⟨_,.mk h,native_result c r f,?_⟩
  intro q outside frame
  have noOutput (i : Fin 3) : ¬(BlsG2Neg.coordinateRegion (destination c.cpu) i).Contains q :=
    fun hit => outside (BlsG2Neg.coordinate_inside c.outputExtent i hit)
  have eq : complete c.cpu = afterFrame (afterFp2 c.cpu) := frame_exit _
  rw [eq,after_frame_memory,f.frame_callee r (noOutput 1) (fun h => frame (r.stack_inside h))]
  exact c.prepared_preserves frame (noOutput 0) (noOutput 2)

#print axioms Serial.bound
#print axioms Serial.same
#print axioms execute
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
