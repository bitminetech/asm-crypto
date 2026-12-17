import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexVerified
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region Address)
open Crypto.Reference.KzgCellIndices (check)

variable {s v u w : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {tick : Nat} {es : Trace}

theorem Launch.indices_return (h : Launch s v u .indices base) (a : EntryData s b q fixed)
    {ctx : IndexEntry.Resources b (stack s) fixed (base := CallSite.indices.target base) u}
    (entry : IndexEntry b q (stack s) fixed (CallSite.indices.target base) u)
    (actual : IndexEntry.Checked entry a.regions ctx tick es w) :
    w.rip = CallSite.indices.link base ∧
    statusWord w = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number ∧
    Restored v w ∧ b.Stable q (byteView v.mem) (byteView w.mem) := by
  have r := actual.result
  have stable : b.Stable q (byteView u.mem) (byteView w.mem) := by
    have keep (region : Region) (sub : ∀ p, region.Contains p → b.scratch.Contains p) :
        Same (byteView u.mem) (byteView w.mem) region :=
      fun p hp => actual.keeps p (.inr (.inr (.inl (sub p hp))))
    exact ⟨fun r hr p hp => actual.keeps p (.inl (.inl ⟨r,hr,hp⟩)),
      keep _ (entry.ready.inside _ (by simp)).2,keep _ (entry.ready.inside _ (by simp)).2,
      fun p hp => actual.keeps p (.inr (.inr (.inr hp)))⟩
  refine ⟨r.returns.trans h.link,actual.status,?_,h.preserved a entry.ready stable⟩
  have kept : Same (byteView u.mem) (byteView w.mem) (locals (saved s)) :=
    fun p hp => actual.keeps p (.inr (.inl (a.local_inside p hp)))
  rw [← h.localEq] at kept
  exact ⟨r.stack.trans h.sp,r.live,h.localData.trans kept,
    (r.saved 0).trans h.saved0,
    (r.saved 1).trans h.saved1,
    (r.saved 2).trans h.saved2,
    (r.saved 3).trans h.saved3,
    (r.saved 4).trans h.saved4,
    (r.saved 5).trans h.saved5⟩

inductive CheckedIndices (base : Address) (b : Buffers) (q : Request) (s : Cpu) : Prop
  | good (ok : check (indexBytes q.cellIndices) = .ok)
      (head : AtHead s b q .proof 0) (pos : Located base .proofBound s)
  | bad (fail : check (indexBytes q.cellIndices) = .cellIndex)
      (status : statusWord s = 16) (pos : Located base (.leave .forward) s)
      (work : Working s b q q.m)

theorem Launch.indices_next (h : Launch s v u .indices base) (a : EntryData s b q fixed)
    {ctx : IndexEntry.Resources b (stack s) fixed (base := CallSite.indices.target base) u}
    (entry : IndexEntry b q (stack s) fixed (CallSite.indices.target base) u)
    (actual : IndexEntry.Checked entry a.regions ctx tick es w)
    (before : Working v b q q.m) (valid : BranchTargets base) :
    ∃ xs z, Path base w xs z ∧ xs.length ≤ 2 ∧ CheckedIndices base b q z := by
  obtain ⟨pc,status,abi,kept⟩ := h.indices_return a entry actual
  have active := (before.resume abi kept).1
  obtain ⟨path,pos,_,same,_,keep⟩ := StatusSite.indices.step (base := base) pc active.live valid
  have work := keep active
  rw [StatusSite.dest,status] at pos
  cases verdict : check (indexBytes q.cellIndices) with
  | ok =>
    rw [verdict,if_pos (by decide)] at pos
    obtain ⟨step,head,next⟩ := work.proof_path pos
    exact ⟨_,_,path.append step,by simp,.good verdict head next⟩
  | cellIndex =>
    rw [verdict,if_neg (by decide)] at pos
    rw [verdict] at status
    exact ⟨_,_,path,by simp,.bad verdict (same.trans status) pos work⟩

theorem CheckedIndices.rejected (h : CheckedIndices base b q s)
    (bad : check (indexBytes q.cellIndices) = .cellIndex)
    (points : Scanned q.commitOK none) (indices : Scanned q.indexOK none) :
    Located base (.leave .forward) s ∧ reference b.scratch.bytes q = (statusWord s,none) := by
  cases h with
  | good ok _ _ => rw [ok] at bad;cases bad
  | bad _ st pos work =>
    rw [st]
    exact ⟨pos,(Rejection.cellIndex points indices bad).result work.ready⟩

#print axioms Launch.indices_return
#print axioms Launch.indices_next
#print axioms CheckedIndices.rejected
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
