import Proofs.BlsAggregate.RISCVIteration
import Proofs.BlsAggregate.RISCVCompress
import Proofs.BlsAggregate.RISCVExitPath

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

structure FinalResources (s : CPU) extends LoopResources s where
  compress : ∀ {t p}, Reached s t → Encoding s p t →
    ∃ c : BlsG2Compress.RISCV64.Caller (Child.compress.receiver s.pc), c.cpu = t

def publishBound := 3 + BlsG2Compress.RISCV64.instructionBound + 2

theorem compress_pair (same : Public o b) (a : FinalResources o) (d : FinalResources b)
    (rs : Reached o s) (rt : Reached b t)
    (l : Compressing o p s) (r : Compressing b p t) :
    ∃ e x y, Walk s e x ∧ Walk t e y ∧
      e.length ≤ 3 + BlsG2Compress.RISCV64.instructionBound ∧ Encoded o p x ∧ Encoded b p y := by
  have pa : Walk s (compressTrace s) (compressEntry s) := .scalar (rs.code a.toLoopResources) wrapper_sail_image
    (compress_path o.pc s l.position.pc (rs.code a.toLoopResources).loaded (rs.grants a.toLoopResources))
  have pb : Walk t (compressTrace t) (compressEntry t) := .scalar (rt.code d.toLoopResources) wrapper_sail_image
    (compress_path b.pc t r.position.pc (rt.code d.toLoopResources).loaded (rt.grants d.toLoopResources))
  have ha := l.enter
  have hb := r.enter
  obtain ⟨left,ea⟩ := a.compress (rs.more pa) ha
  have other : ∃ c : BlsG2Compress.RISCV64.Caller (Child.compress.receiver o.pc), c.cpu = compressEntry t := by
    rw [same.pc];exact d.compress (rt.more pb) hb
  obtain ⟨right,eb⟩ := other
  rw [← ea] at ha pa
  rw [← eb] at hb pb
  obtain ⟨x,y,e,n,ax,bx,hx,hy⟩ := compress_children a.placed d.placed same.pc same.stack same.layout same.dest ha hb
  obtain ⟨args,len⟩ := compress_public s t (by rw [l.position.pc,r.position.pc,same.pc])
  rw [← args] at pb
  refine ⟨_,x,y,pa.append ax,pb.append bx,?_,hx,hy⟩
  rw [List.length_append,len]
  exact Nat.add_le_add (Nat.le_refl _) n

theorem publish_pair (same : Public o b) (a : FinalResources o) (d : FinalResources b)
    (ks : entries o = k::tail) (kt : entries b = k::tail)
    (l : (model o).done (loop G1.zero (k::tail)) s) (r : (model b).done (loop G1.zero (k::tail)) t) :
    ∃ e x y, Walk s e x ∧ Walk t e y ∧
      e.length ≤ publishBound ∧ Exit o x ∧ Exit b y := by
  cases val : loop G1.zero (k::tail) with
  | error err =>
    rw [val] at l r
    change Reached o s ∧ Rejected o s at l
    change Reached b t ∧ Rejected b t at r
    have x : Walk s (observations invalidSignature s) (execute invalidSignature s) :=
      .scalar (l.1.code a.toLoopResources) wrapper_sail_image
        (invalid_path o.pc s l.2.pc (l.1.code a.toLoopResources).loaded (l.1.grants a.toLoopResources))
    have y : Walk t (observations invalidSignature t) (execute invalidSignature t) :=
      .scalar (r.1.code d.toLoopResources) wrapper_sail_image
        (invalid_path b.pc t r.2.pc (r.1.code d.toLoopResources).loaded (r.1.grants d.toLoopResources))
    have obs : observations invalidSignature s = observations invalidSignature t := by
      rw [invalid_events,invalid_events,l.2.pc,r.2.pc,same.pc]
    rw [← obs] at y
    refine ⟨_,_,_,x,y,?_,invalid_exit a.placed l.2 ks val,invalid_exit d.placed r.2 kt val⟩
    rw [invalid_events]
    unfold publishBound
    change 1 ≤ 3 + BlsG2Compress.RISCV64.instructionBound + 2
    omega
  | ok p =>
    rw [val] at l r
    change Reached o s ∧ Compressing o p s at l
    change Reached b t ∧ Compressing b p t at r
    obtain ⟨e,x,y,px,py,n,hx,hy⟩ := compress_pair same a d l.1 r.1 l.2 r.2
    have g : Walk x (observations success x) (execute success x) :=
      .scalar ((l.1.more px).code a.toLoopResources) wrapper_sail_image
        (success_path o.pc x hx.pc ((l.1.more px).code a.toLoopResources).loaded ((l.1.more px).grants a.toLoopResources))
    have h : Walk y (observations success y) (execute success y) :=
      .scalar ((r.1.more py).code d.toLoopResources) wrapper_sail_image
        (success_path b.pc y hy.pc ((r.1.more py).code d.toLoopResources).loaded ((r.1.more py).grants d.toLoopResources))
    have obs : observations success x = observations success y := by
      rw [success_events,success_events,hx.pc,hy.pc,same.pc]
    rw [← obs] at h
    refine ⟨_,_,_,px.append g,py.append h,?_,success_exit a.placed hx ks val,success_exit d.placed hy kt val⟩
    rw [List.length_append,success_events]
    exact Nat.add_le_add n (Nat.le_refl 2)

#print axioms compress_pair
#print axioms publish_pair

end Crypto.BlsAggregate.RISCV64
