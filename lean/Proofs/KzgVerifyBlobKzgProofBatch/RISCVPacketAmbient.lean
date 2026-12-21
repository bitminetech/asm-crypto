import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSerial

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


open Crypto.BlsFp6Mul.RISCV64 (view poly_restore_replay)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.BlsG2Neg (riscvInstructions)

inductive FullPath (base : Address) (s : CPU) : Events → CPU → Prop where
  | mk {i j t a b d}
      (head : Crypto.Poly1305.RISCV64.Replay riscvInstructions base s (wrapperPrefix ++ [call]) a i)
      (pc : i.pc = calleeBase base)
      (inner : Crypto.BlsFp2NegStandard.RISCV64.Path i i b j)
      (last : Crypto.Poly1305.RISCV64.Replay riscvInstructions base j afterCall d t) :
      FullPath base s (a ++ b ++ d) t

structure Resumed {base : Address} (c : AmbientInvocation base) (t : CPU) : Prop where
  result : Crypto.BlsG2Neg.RISCV64.Result (clipped c) (view (scope base c.cpu) t)
  outside : ∀ q, ¬(pointRegion (destination c.cpu)).Contains q → ¬(frameRegion c.cpu).Contains q →
    t.mem.cells q = c.cpu.mem.cells q

variable {base : Address} {c : AmbientInvocation base} {e : Events} {t : CPU}

theorem Resumed.negation (h : Resumed c t) :
    BlsG2Neg.EthLibResult (pointAt c.cpu.mem (source c.cpu))
      (pointAt t.mem (destination c.cpu)) := by
  simpa only [clipped,source,destination,Crypto.BlsFp6Mul.RISCV64.view_register,Crypto.BlsFp6Mul.RISCV64.view_mem,pointAt_restricted] using h.result.ethlib

theorem restore (c : AmbientInvocation base) :
    ∃ e t, Serial (clipped c) e ∧ Resumed c t ∧ FullPath base c.cpu e t := by
  obtain ⟨e,serial,frame⟩ := execute (clipped c)
  cases serial with
  | mk h =>
    have ready := ready_call (clipped c)
    obtain ⟨i,head,first,kept⟩ := poly_restore_replay (scope := scope base c.cpu) h.setup c.cpu rfl
    have pc : i.pc = calleeBase base := (congrArg CPU.pc first).symm.trans ready.pc
    obtain ⟨j,inner,second,middle⟩ := restore_child h.child i i first (by
      intro image
      have same := congrArg CPU.pc first
      cases image <;> simp only [Crypto.BlsFp2NegStandard.RISCV64.Image.addr,
        Crypto.BlsFp2NegStandard.RISCV64.calleeAddr] <;> rw [same] <;> rfl)
    obtain ⟨t,last,projected,tail⟩ := poly_restore_replay h.suffix j second
    refine ⟨_,t,.mk h,⟨?_,?_⟩,.mk head pc inner last⟩
    · rw [← projected]
      exact frame.result
    · intro q outside away
      have miss : ¬(scope base c.cpu).exclusive q := fun hit => hit.elim outside away
      exact (tail q miss).trans ((middle q miss).trans (kept q miss))

#print axioms Resumed.negation
#print axioms restore
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
