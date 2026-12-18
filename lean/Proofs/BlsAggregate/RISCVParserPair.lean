import Proofs.BlsAggregate.RISCVPlatform
import Proofs.BlsAggregate.RISCVRestoreWalk

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsG2Uncompress.RISCV64 (Invocation SerialStart Entire SerialDone scope proofView
  callerBytes caller_view serial_paired callerStack callerOutput)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.RISCV64 (sqrt_restricted_cell_exclusive)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

theorem parser_return {c : Invocation base} (v : Placed o) (align : o.pc.toNat % 2 = 0)
    (h : Parsing o i k p c.cpu) (a : SerialStart base (proofView base c.cpu))
    (path : Entire base (proofView base c.cpu) e t) (z : SerialDone (proofView base c.cpu) t) :
    ∃ x, Run c.cpu e x ∧ Decompressed o i k p x := by
  obtain ⟨x,run,seen,frame⟩ := restore_walk (path.walk c.wrapper a)
    (full := c.cpu) (sc := scope base c.cpu) rfl
  rw [seen] at z
  refine ⟨x,⟨run,z.fixed⟩,h.finish v align ?_ (fun y off outside => frame y (fun h => h.elim off outside))⟩
  refine ⟨⟨?_,z.stack,?_⟩,⟨z.address,z.saved⟩,z.fixed,?_⟩
  · rw [← caller_view (scope base c.cpu) c.cpu]
    exact z.status
  · intro q ok
    have key := z.coordinates q (by rw [proofView,caller_view];exact ok)
    simp only [view_mem,readPoint,readFp2,readWords,restricted_read64] at key
    exact key
  · intro bad y hit
    have eq := z.rollback (by rw [proofView,caller_view];exact bad) y hit
    change (Crypto.BlsFp6Mul.RISCV64.restrictMem (scope base c.cpu) x.mem).cells y =
      (Crypto.BlsFp6Mul.RISCV64.restrictMem (scope base c.cpu) c.cpu.mem).cells y at eq
    rw [sqrt_restricted_cell_exclusive (scope base c.cpu) _ y (.inr hit),sqrt_restricted_cell_exclusive (scope base c.cpu) _ y (.inr hit)] at eq
    exact eq

theorem parse_children {a d : Invocation base} (v : Placed o) (w : Placed b)
    (same : o.pc = b.pc) (aligned : o.pc.toNat % 2 = 0)
    (stack : o.reg 2#5 = b.reg 2#5) (layout : header o = header b)
    (l : Parsing o i k p a.cpu) (r : Parsing b i k p d.cpu) :
    ∃ e x y, e.length ≤ BlsG2Uncompress.RISCV64.instructionBound ∧
      Run a.cpu e x ∧ Run d.cpu e y ∧ Decompressed o i k p x ∧ Decompressed b i k p y := by
  obtain ⟨sa⟩ := a.start
  obtain ⟨sd⟩ := d.start
  have pub := parser_input same stack layout l r
  obtain ⟨e,x,y,n,ax,by',hx,hy⟩ := serial_paired sa sd (pub.project base)
  obtain ⟨u,pu,hu⟩ := parser_return (c := a) v aligned l sa ax hx
  obtain ⟨t,pt,ht⟩ := parser_return (c := d) w (same ▸ aligned) r sd by' hy
  exact ⟨e,u,t,n,pu,pt,hu,ht⟩

#print axioms parser_return
#print axioms parse_children

end Crypto.BlsAggregate.RISCV64
