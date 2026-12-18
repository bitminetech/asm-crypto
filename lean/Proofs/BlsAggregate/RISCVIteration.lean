import Proofs.BlsAggregate.RISCVLoop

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

theorem Added.progress (v : Placed o) (a : Added o i p s) (rs : Reached o (rotate s))
    (cur : (header o).Cursor o.mem i k tail) :
    (model o).atIndex (i+1) tail p (rotate s) := by
  have next := a.next v cur
  cases tail <;> exact ⟨rs,next⟩

theorem sum_pair (same : Public o b) (a : LoopResources o) (d : LoopResources b)
    (rs : Reached o s) (rt : Reached b t) (l : Adding o i p q s) (r : Adding b i p q t)
    (ca : (header o).Cursor o.mem i k tail) (cb : (header b).Cursor b.mem i k tail) :
    ∃ e x y, Walk s e x ∧ Walk t e y ∧
      e.length ≤ sumBound ∧ (model o).atIndex (i+1) tail (G1.add p q) x ∧
      (model b).atIndex (i+1) tail (G1.add p q) y := by
  have pa : Walk s (addTrace s) (addEntry s) := .scalar (rs.code a) wrapper_sail_image
    (add_path o.pc s l.position.pc (rs.code a).loaded (rs.grants a))
  have pb : Walk t (addTrace t) (addEntry t) := .scalar (rt.code d) wrapper_sail_image
    (add_path b.pc t r.position.pc (rt.code d).loaded (rt.grants d))
  have ha := l.enter
  have hb := r.enter
  obtain ⟨left,ea⟩ := a.add (rs.more pa) ha
  have other : ∃ c : BlsG2Add.RISCV64.Caller (Child.add.receiver o.pc), c.cpu = addEntry t := by
    rw [same.pc];exact d.add (rt.more pb) hb
  obtain ⟨right,eb⟩ := other
  rw [← ea] at ha pa
  rw [← eb] at hb pb
  obtain ⟨x,y,e,n,ax,bx,hx,hy⟩ := add_children (a := left) (b := right) a.placed d.placed same.pc same.stack ha hb
  have rx := rs.more (pa.append ax)
  have ry := rt.more (pb.append bx)
  have ga : Walk x (rotationTrace x) (rotate x) := .scalar (rx.code a) wrapper_sail_image
    (rotation_path o.pc x hx.position.pc (rx.code a).loaded (rx.grants a))
  have gb : Walk y (rotationTrace y) (rotate y) := .scalar (ry.code d) wrapper_sail_image
    (rotation_path b.pc y hy.position.pc (ry.code d).loaded (ry.grants d))
  obtain ⟨args,len⟩ := add_public s t (same.positions l.position r.position)
  obtain ⟨back,m⟩ := rotation_public x y (same.positions hx.position hy.position)
  rw [← args] at pb
  rw [← back] at gb
  have xa := (pa.append ax).append ga
  have xb := (pb.append bx).append gb
  refine ⟨_,_,_,xa,xb,?_,hx.progress a.placed (rs.more xa) ca,hy.progress d.placed (rt.more xb) cb⟩
  rw [List.length_append,List.length_append,len,m,n]
  exact Nat.le_refl _

theorem iteration (same : Public o b) (a : LoopResources o) (d : LoopResources b) :
    (model o).PairedRound (model b) roundBound := by
  intro i k tail p s t left right
  change Reached o s ∧ RoundReady o i (k::tail) p s at left
  change Reached b t ∧ RoundReady b i (k::tail) p t at right
  obtain ⟨e,x,y,pa,pb,n,v,w⟩ := parsed_pair same a d left.1 right.1 left.2 right.2
  have rx := left.1.more pa
  have ry := right.1.more pb
  cases key : G2.uncompress k with
  | error err =>
    refine ⟨e,_,_,pa,pb,Nat.le_trans n (Nat.le_add_right _ _),?_,?_⟩
    · rw [LoopModel.after,key];exact ⟨rx,v.rejected key⟩
    · rw [LoopModel.after,key];exact ⟨ry,w.rejected key⟩
  | ok q =>
    obtain ⟨f,z,j,ga,gb,m,fa,fb⟩ := sum_pair same a d rx ry (v.adding key) (w.adding key)
      (k := k) (tail := tail) ⟨left.2.suffix⟩ ⟨right.2.suffix⟩
    refine ⟨_,z,j,pa.append ga,pb.append gb,?_,?_,?_⟩
    · rw [List.length_append];exact Nat.add_le_add n m
    · rw [LoopModel.after,key];exact fa
    · rw [LoopModel.after,key];exact fb

theorem aggregate (same : Public o b) (a : LoopResources o) (d : LoopResources b)
    (rs : Reached o s) (rt : Reached b t)
    (l : RoundReady o 0 (k::tail) G1.zero s) (r : RoundReady b 0 (k::tail) G1.zero t) :
    ∃ e x y, Walk s e x ∧ Walk t e y ∧
      e.length ≤ (k::tail).length * roundBound ∧
      (model o).done (loop G1.zero (k::tail)) x ∧ (model b).done (loop G1.zero (k::tail)) y :=
  LoopModel.nonempty (model o) (model b) (iteration same a d) k tail ⟨rs,l⟩ ⟨rt,r⟩

#print axioms Added.progress
#print axioms sum_pair
#print axioms iteration
#print axioms aggregate

end Crypto.BlsAggregate.RISCV64
