import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItems
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
namespace Iteration
variable {s v u w : CPU} {b : Buffers} {q : Request} {base : Address}
    {j : Iteration} {i : Fin (j.size q)}

structure Response (base : Address) (b : Buffers) (q : Request) (j : Iteration)
    (i : Fin (j.size q)) (v w : CPU) : Prop where
  link : w.pc = j.site.call.link base
  accepted : statusWord w = 0 ↔ j.validItem q i
  restored : Restored v w
  stable : b.Stable q v.mem w.mem
  error : statusWord w ≠ 0 → j.site.error.status (statusWord w) = j.failure

inductive Step (base : Address) (b : Buffers) (q : Request) (j : Iteration)
    (i : Fin (j.size q)) (u : CPU) : Prop
  | success (ok : j.validItem q i) (head : AtHead u b q j.phase (i.val+1))
      (loc : Located base (testBlock j.phase) u)
  | failure (bad : ¬ j.validItem q i) (ready : b.Ready q)
      (loc : Located base (.leave j.site.error) u)
      (status : j.site.error.status (statusWord u) = j.failure)

theorem Response.next (r : Response base b q j i v w)
    (pending : Pending base b q j i.val v) :
    ∃ xs u, Path base w xs u ∧
      xs.map Prod.fst = (if statusWord w = 0 then [j.site.branch,j.site.ok] else [j.site.branch]) ∧
      Step base b q j i u := by
  obtain ⟨work,cursorAt⟩ := j.recover pending.work pending.index r.restored r.stable
  by_cases pass : statusWord w = 0
  · have lt : i.val < j.phase.count q := by rw [← j.count_eq work.ready.lengths]; exact i.isLt
    obtain ⟨path,head,loc⟩ := j.continue_path lt work cursorAt r.link pass
    exact ⟨_,_,path,by rw [if_pos pass];rfl,.success (r.accepted.mp pass) head loc⟩
  · obtain ⟨path,loc,_,word⟩ := j.site.error_path r.link pass
    exact ⟨_,_,path,by rw [if_neg pass];rfl,
      .failure (fun h => pass (r.accepted.mpr h)) work.ready loc (by rw [word];exact r.error pass)⟩

theorem Step.failed (step : Step base b q j i u)
    (prior : j.prior q) (failed : Scanned (j.validItem q) (some i)) :
    Located base (.leave j.site.error) u ∧
    reference b.scratch.bytes q = (j.site.error.status (statusWord u),none) := by
  cases step with
  | success good _ _ => exact False.elim (failed.invalid good)
  | failure _ ready here status => rw [status];exact ⟨here,(j.reject prior failed).result ready⟩

theorem Response.same {v' w' : CPU} (a : Response base b q j i v w)
    (d : Response base b q j i v' w') :
    statusWord w = 0 ↔ statusWord w' = 0 := a.accepted.trans d.accepted.symm

#print axioms Response.next
#print axioms Step.failed
#print axioms Response.same
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
