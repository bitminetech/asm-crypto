import Proofs.KzgCellChallenge.RISCVTraversalPublic
import Proofs.KzgCellChallenge.RISCVTranscript

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op Replay observations publicPath execute execute_append)

private theorem join_public {a b : List Op} {s t x y : CPU}
    (left : execute a s = x) (right : execute a t = y)
    (ha : observations a s = observations a t) (hb : observations b x = observations b y) :
    observations (a ++ b) s = observations (a ++ b) t := by
  simp only [observed_append, left, right, ha, hb]

private theorem reset_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU} (left : CommitmentLoop a a.args.commitments.size s)
    (right : CommitmentLoop b b.args.commitments.size t) :
    observations (Loop.commitments.guard ++ reset) s = observations (Loop.commitments.guard ++ reset) t := by
  have matched := congrArg (BitVec.ofNat 64) same.commitments
  have head := guard_public .commitments (left.pc.trans right.pc.symm)
    (left.index.trans (matched.trans right.index.symm)) (left.limit.trans (matched.trans right.limit.symm))
  have p : (commitmentChecked s).pc = (commitmentChecked t).pc := by
    have a := (commit_guard left (Nat.le_refl _)).1
    have b := (commit_guard right (Nat.le_refl _)).1
    simp only [if_pos rfl] at a b
    exact a.trans b.symm
  have accepted : (publicPath reset []).isSome = true := by decide +kernel
  exact join_public rfl rfl head (public_observations accepted p (fun _ hit => (List.not_mem_nil hit).elim))

theorem transcript_observations {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) :
    observations (transcriptOps a.args.commitments.size a.args.entries.size) a.cpu =
      observations (transcriptOps b.args.commitments.size b.args.entries.size) b.cpu := by
  let m := a.args.commitments.size
  let n := a.args.entries.size
  obtain ⟨_, left, l⟩ := prepare_path a
  obtain ⟨_, right, r⟩ := prepare_path b
  obtain ⟨lc, lg⟩ := left.keeps_code a.wrapper a.wrapper_grants
  obtain ⟨rc, rg⟩ := right.keeps_code b.wrapper b.wrapper_grants
  have mFits : 0 + m ≤ b.args.commitments.size := by rw [← same.commitments]; simp [m]
  have nFits : 0 + n ≤ b.args.entries.size := by rw [← same.entries]; simp [n]
  obtain ⟨s, _, ls, ldone, _⟩ := replay_commitments l lc lg m (by simp [m])
  obtain ⟨t, _, rs, rdone, _⟩ := replay_commitments r rc rg m mFits
  obtain ⟨sc, sg⟩ := ls.keeps_code lc lg
  obtain ⟨tc, tg⟩ := rs.keeps_code rc rg
  have ll : CommitmentLoop a a.args.commitments.size s := by simpa only [Nat.zero_add] using ldone
  have rr : CommitmentLoop b b.args.commitments.size t := by simpa only [Nat.zero_add, ← same.commitments] using rdone
  obtain ⟨_, lnext, lstart, _⟩ := enter_records ll sc sg
  obtain ⟨_, rnext, rstart, _⟩ := enter_records rr tc tg
  obtain ⟨uc, ug⟩ := lnext.keeps_code sc sg
  obtain ⟨vc, vg⟩ := rnext.keeps_code tc tg
  obtain ⟨u, _, lu, lstop, _⟩ := replay_records lstart uc ug n (by simp [n])
  obtain ⟨v, _, rv, rstop, _⟩ := replay_records rstart vc vg n nFits
  have matched := congrArg (BitVec.ofNat 64) same.entries
  have stop := guard_public .records (lstop.pc.trans rstop.pc.symm) (lstop.index.trans rstop.index.symm)
    (lstop.limit.trans (matched.trans rstop.limit.symm))
  have cpublic := commitment_traversal_public same l r m (by simp [m])
  have rpublic := record_traversal_public same lstart rstart uc ug vc vg n (by simp [n])
  rw [← same.commitments, ← same.entries]
  have split : transcriptOps m n =
      prepareOps ++ (commitmentLoopOps m ++ ((Loop.commitments.guard ++ reset) ++
        (recordLoopOps n ++ Loop.records.guard))) := by simp only [transcriptOps, List.append_assoc]
  rw [split]
  exact join_public (replay_out left) (replay_out right) (seeded_public same)
    (join_public (replay_out ls) (replay_out rs) cpublic
      (join_public (replay_out lnext) (replay_out rnext) (reset_public same ll rr)
        (join_public (replay_out lu) (replay_out rv) rpublic stop)))

end Crypto.Kzg.CellChallenge.RISCV64
