import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRejectTrace

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)
theorem placed (k : Check) {p : Dispatch.Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (rvFailure k).pc ((test k).map lower) = true ∧
    Placed.checkFragment p (rvFailure k).fail ((exitOps k).map lower) = true := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (rvFailure k).pc ((test k).map lower) &&
      Placed.checkFragment q (rvFailure k).fail ((exitOps k).map lower)) = true := by
    cases k <;> decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ profile)

#print axioms placed

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
theorem rejected_placed {p : Placement} {k : Check} {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (profile : p ∈ riscvShaCalls) (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (rvFailure k).pc)
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (raw : s.reg 10 = k.raw)
    (grants : DataGrants ((exitOps k).map lower) (execute (test k) s)) :
    let t := out k s
    Path p base s (log k s) t ∧ reference v = (t.reg 10,none) ∧
    t.reg 2 = s.reg 2 + 160#64 ∧ t.pc = s.mem.read64 (s.reg 2 + 48#64) &&& ~~~(1#64) ∧
    t.mem = s.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      s.mem.read64 (frameSlotAddress 48 s slot) := by
  let u := execute (test k) s
  let w := execute (report k) u
  have atExit : u.pc = base + BitVec.ofNat 64 (rvFailure k).fail := by
    unfold u
    rw [gate,raw,if_neg k.nonzero.1]
    simp only [pc,BitVec.add_assoc]
    cases k <;> rfl
  have first : Path p base s (observations ((test k).map lower) s) u :=
    Placed.fragment_replay (placed k profile).1 pc code entry (by exact ⟨rfl,trivial⟩)
  have last : Path p base u (observations ((exitOps k).map lower) u) (out k s) := by
    have path := Placed.fragment_replay (placed k profile).2 atExit (by unfold u; rw [gate]; exact ⟨code.bytes,code.readOnly⟩)
      (by unfold u; rw [gate]; exact ⟨entry.align,entry.executable⟩) grants
    cases k <;> exact path
  obtain ⟨value,mem,sp⟩ := reported k u (by unfold u; rw [gate]; exact raw)
  have same : w.mem = s.mem := mem.trans (by unfold u; rw [gate])
  have stack : w.reg 2 = s.reg 2 := sp.trans (by unfold u; rw [gate]; rfl)
  have endRun := leave_effect .blob w
  have eq : out k s = execute (leave .blob) w := by
    unfold out exitOps
    rw [execute_append]
  dsimp only
  refine ⟨first.append last,?_⟩
  change (execute (leave .blob) w).reg 10 = w.reg 10 ∧ _ at endRun
  rw [eq,endRun.1,show w.reg 10 = k.code from value]
  have post := endRun.2
  simp only [frameSlotAddress,same,stack,show w.reg 2#5 = s.reg 2#5 from stack] at post
  exact ⟨fail.answer,post⟩


#print axioms rejected_placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
