import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexVerified
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region Address)
open Crypto.Reference.KzgCellIndices (check)

variable {s v u w : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {tick : Nat} {es : Trace}

theorem Launch.indices_return (h : Launch s v u .indices base) (a : EntryData s b q fixed)
    {ctx : IndexEntry.Resources b (stack s) fixed (base := CallSite.indices.target base) u}
    (entry : IndexEntry b q (stack s) fixed (CallSite.indices.target base) u)
    (actual : IndexEntry.Checked entry a.regions ctx tick es w) :
    w.pc = CallSite.indices.link base ∧
    statusWord w = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number ∧
    Restored v w ∧ b.Stable q v.mem w.mem := by
  have r := actual.result
  have stable : b.Stable q u.mem w.mem := by
    have keep (region : Region) (sub : ∀ p, region.Contains p → b.scratch.Contains p) :
        Same u.mem w.mem region :=
      fun p hp => actual.keeps p (.inr (.inr (.inl (sub p hp))))
    exact ⟨fun r hr p hp => actual.keeps p (.inl (.inl ⟨r,hr,hp⟩)),
      keep _ (entry.ready.inside _ (by simp)).2,keep _ (entry.ready.inside _ (by simp)).2,
      fun p hp => actual.keeps p (.inr (.inr (.inr hp)))⟩
  refine ⟨r.returns.trans h.link,actual.status,?_,h.preserved a entry.ready stable⟩
  exact ⟨(r.saved 2#5 (by decide)).trans h.sp,(r.saved 3#5 (by decide)).trans h.gp,
    (r.saved 4#5 (by decide)).trans h.tp,
    (r.saved 9#5 (by decide)).trans h.saved0,
    (r.saved 18#5 (by decide)).trans h.saved1,
    (r.saved 19#5 (by decide)).trans h.saved2,
    (r.saved 20#5 (by decide)).trans h.saved3,
    (r.saved 21#5 (by decide)).trans h.saved4,
    (r.saved 22#5 (by decide)).trans h.saved5,
    (r.saved 23#5 (by decide)).trans h.saved6,
    (r.saved 24#5 (by decide)).trans h.saved7,
    (r.saved 25#5 (by decide)).trans h.saved8,
    (r.saved 26#5 (by decide)).trans h.saved9⟩

inductive CheckedIndices (base : Address) (b : Buffers) (q : Request) (s : CPU) : Prop
  | good (ok : check (indexBytes q.cellIndices) = .ok)
      (head : AtHead s b q .proof 0) (pos : Located base .proofBound s)
  | bad (fail : check (indexBytes q.cellIndices) = .cellIndex)
      (status : statusWord s = 16) (pos : Located base (.leave .forward) s)
      (work : Working s b q q.m)

theorem Launch.indices_next (h : Launch s v u .indices base) (a : EntryData s b q fixed)
    {ctx : IndexEntry.Resources b (stack s) fixed (base := CallSite.indices.target base) u}
    (entry : IndexEntry b q (stack s) fixed (CallSite.indices.target base) u)
    (actual : IndexEntry.Checked entry a.regions ctx tick es w)
    (before : Working v b q q.m) :
    ∃ xs z, Path base w xs z ∧ xs.length ≤ 2 ∧ CheckedIndices base b q z := by
  obtain ⟨pc,status,abi,kept⟩ := h.indices_return a entry actual
  have active := (before.resume abi kept).1
  obtain ⟨path,pos,_,same,_,keep⟩ := StatusSite.indices.step (base := base) pc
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
