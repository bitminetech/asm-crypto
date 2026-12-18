import Proofs.BlsAggregate.RISCVFinish

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.BlsFp2Sgn0.RISCV64 (execute)

structure SamePublic (s t : CPU) : Prop extends Public s t where
  input : listBase s = listBase t
  link : s.reg 1#5 = t.reg 1#5
  signatures : entries s = entries t

def instructionBound (s : CPU) := (entries s).length * roundBound + publishBound + 437

theorem to_exit (a : Resources s) (b : Resources t) (same : SamePublic s t) :
    ∃ e x y, Walk s e x ∧ Walk t e y ∧
      e.length ≤ (entries s).length * roundBound + publishBound + 422 ∧ Exit s x ∧ Exit t y := by
  obtain ⟨l,pa⟩ := a.capture_path
  obtain ⟨r,pb⟩ := b.capture_path
  rw [← capture_public same.pc same.stack same.input] at pb
  have count : (entries s).length = (header s).count := Header.count_eq _ _
  have size : (observations capture s).length = 19 := by rw [observations_length];rfl
  have ra : Reached s (afterCapture s) := pa.stable
  have rb : Reached t (afterCapture t) := pb.stable
  cases ks : entries s with
  | nil =>
    have kt := same.signatures.symm.trans ks
    have x : Walk (afterCapture s) (observations emptyList (afterCapture s)) (execute emptyList (afterCapture s)) :=
      .scalar (ra.code a.toLoopResources) wrapper_sail_image
        (empty_path _ _ (l.empty_pc ks) (ra.code a.toLoopResources).loaded (ra.grants a.toLoopResources))
    have y : Walk (afterCapture t) (observations emptyList (afterCapture t)) (execute emptyList (afterCapture t)) :=
      .scalar (rb.code b.toLoopResources) wrapper_sail_image
        (empty_path _ _ (r.empty_pc kt) (rb.code b.toLoopResources).loaded (rb.grants b.toLoopResources))
    have obs : observations emptyList (afterCapture s) = observations emptyList (afterCapture t) := by
      rw [empty_events,empty_events,l.empty_pc ks,r.empty_pc kt,same.pc]
    rw [← obs] at y
    refine ⟨_,_,_,pa.append x,pb.append y,?_,empty_exit a.placed l ks,empty_exit b.placed r kt⟩
    rw [List.length_append,size,empty_events,List.length_cons,List.length_cons,List.length_nil]
    omega
  | cons k tail =>
    have kt := same.signatures.symm.trans ks
    have nz : (header s).count ≠ 0 := by rw [← count,ks,List.length_cons];omega
    obtain ⟨_,m,px,py,hx,hy⟩ := start_pair same.toPublic a b ra rb l r nz
    rw [ks] at hx
    rw [kt] at hy
    have startA := pa.append px
    have startB := pb.append py
    obtain ⟨_,_,_,lu,rv,n,hu,hv⟩ := aggregate same.toPublic a.toLoopResources b.toLoopResources
      startA.stable startB.stable hx hy
    obtain ⟨_,_,_,ex,ey,g,fx,fy⟩ := publish_pair same.toPublic a.toFinalResources b.toFinalResources ks kt hu hv
    refine ⟨_,_,_,(startA.append lu).append ex,(startB.append rv).append ey,?_,fx,fy⟩
    simp only [List.length_append,size]
    omega

theorem paired_serial (a : Resources s) (b : Resources t) (same : SamePublic s t) :
    ∃ u v e, Walk s e u ∧ Walk t e v ∧ e.length ≤ instructionBound s ∧
      SerialResult s u ∧ SerialResult t v := by
  obtain ⟨e,x,y,l,r,n,f,g⟩ := to_exit a b same
  obtain ⟨sa,ra⟩ := finish a l f
  obtain ⟨sb,rb⟩ := finish b r g
  have eq : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,same.stack]
  have ret : observations restore x = observations restore y := restore_public
    (by rw [f.pc,g.pc,same.pc]) (by rw [f.stack,g.stack,eq])
  rw [← ret] at sb
  refine ⟨_,_,_,sa,sb,?_,ra,rb⟩
  have last : (observations restore x).length = 15 := by rw [observations_length];rfl
  rw [List.length_append,last,instructionBound]
  omega

#print axioms to_exit
#print axioms paired_serial

end Crypto.BlsAggregate.RISCV64
