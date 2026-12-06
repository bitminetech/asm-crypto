import Proofs.KzgCellChallenge.RISCVPublic

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_zero)
open Crypto.Poly1305.RISCV64 (Op Replay publicPath observations execute)

private theorem setup_public {s t : CPU} (pc : s.pc = t.pc) (request : s.reg 18#5 = t.reg 18#5)
    (index : s.reg 23#5 = t.reg 23#5)
    (table : s.mem.read64 (s.reg 18#5 + 8#64) = t.mem.read64 (t.reg 18#5 + 8#64)) :
    observations commitmentArgs s = observations commitmentArgs t := by
  let first := commitmentArgs.take 2
  let rest := commitmentArgs.drop 2
  have head : (publicPath first [18#5]).isSome = true := by decide +kernel
  have tail : (publicPath rest [0#5,6#5,7#5]).isSome = true := by decide +kernel
  have next (s : CPU) :
      (execute first s).pc = s.pc + 8#64 ∧
      (execute first s).reg 6#5 = s.mem.read64 (s.reg 18#5 + 8#64) ∧
      (execute first s).reg 7#5 = s.reg 23#5 <<< 3 := by
    simp (config := {decide := true}) [first, commitmentArgs, scalar, liftInstruction, execute,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_write,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, BitVec.add_assoc]
  have p : (execute first s).pc = (execute first t).pc := by rw [(next s).1, (next t).1, pc]
  have x6 := (next s).2.1.trans (table.trans (next t).2.1.symm)
  have x7 : (execute first s).reg 7#5 = (execute first t).reg 7#5 := by
    rw [(next s).2.2, (next t).2.2, index]
  have pub := public_observations tail p (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (reg_zero _).trans (reg_zero _).symm
    · exact x6
    · exact x7)
  rw [show commitmentArgs = first ++ rest by rfl, observed_append, observed_append, pub]
  rw [public_observations head pc (fun r h => by obtain rfl := List.mem_singleton.mp h; exact request)]

theorem commitment_trace_split (s : CPU) :
    observations commitmentRoundOps s =
      ((observations Loop.commitments.guard s ++ observations commitmentArgs (commitmentChecked s)) ++
      observations (copyRounds 6) (commitmentCopyStart s)) ++
      observations Loop.commitments.back (commitmentCopied s) := by
  unfold commitmentRoundOps
  simp only [observed_append, Crypto.Poly1305.RISCV64.execute_append, copy_rounds_exec,
    commitmentChecked, commitmentCopyStart, commitmentCopied]

set_option maxHeartbeats 2500000 in
theorem commitment_round_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU} {i : Nat} (left : CommitmentLoop a i s) (right : CommitmentLoop b i t)
    (ai : i < a.args.commitments.size) (bi : i < b.args.commitments.size) :
    observations commitmentRoundOps s = observations commitmentRoundOps t := by
  let xs := commitmentChecked s
  let xt := commitmentChecked t
  let ys := commitmentCopyStart s
  let yt := commitmentCopyStart t
  let za := commitmentCopied s
  let zb := commitmentCopied t
  let j : Fin a.args.commitments.size := ⟨i, ai⟩
  let k : Fin b.args.commitments.size := ⟨i, bi⟩
  have sa := run_commitment left ai
  have sb := run_commitment right bi
  have la := commit_guard left (by omega)
  have lb := commit_guard right (by omega)
  have va : MemoryView a xs.mem := la.2.1.symm ▸ left.view
  have vb : MemoryView b xt.mem := lb.2.1.symm ▸ right.view
  have reqA : xs.reg 18#5 = a.request.base := (la.2.2 _).trans left.request
  have reqB : xt.reg 18#5 = b.request.base := (lb.2.2 _).trans right.request
  have idxA : xs.reg 23#5 = BitVec.ofNat 64 i := (la.2.2 _).trans left.index
  have idxB : xt.reg 23#5 = BitVec.ofNat 64 i := (lb.2.2 _).trans right.index
  have dstA : xs.reg 22#5 = commitmentDest a i := (la.2.2 _).trans left.dest
  have dstB : xt.reg 22#5 = commitmentDest b i := (lb.2.2 _).trans right.dest
  have anchor : xs.mem.read64 (xs.reg 18#5 + 8#64) = xt.mem.read64 (xt.reg 18#5 + 8#64) := by
    rw [reqA, reqB]
    exact (va.requestWord 1).trans (same.table.trans (vb.requestWord 1).symm)
  have prepared := setup_public (sa.guardPC.trans sb.guardPC.symm) (reqA.trans (same.request.trans reqB.symm))
    (idxA.trans idxB.symm) anchor
  have ga := commit_ready va reqA j idxA dstA
  have gb := commit_ready vb reqB k idxB dstB
  have src : ys.reg 14#5 = yt.reg 14#5 := ga.2.2.1.trans ((common_pointers same i ai bi).trans gb.2.2.1.symm)
  have target : ys.reg 22#5 = yt.reg 22#5 := ga.2.2.2.1.trans ((common_dst same i).trans gb.2.2.2.1.symm)
  have copied := copy_public 6 6 (by decide) (by decide) (by decide) sa.rights sb.rights
    (sa.setupPC.trans sb.setupPC.symm) src target sa.count sb.count
  have head := guard_public .commitments (left.pc.trans right.pc.symm) (left.index.trans right.index.symm)
    (left.limit.trans ((congrArg (BitVec.ofNat 64) same.commitments).trans right.limit.symm))
  have tail := back_public .commitments (sa.copiedPC.trans sb.copiedPC.symm)
  rw [commitment_trace_split, commitment_trace_split]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head prepared) copied) tail

theorem commitment_traversal_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU} {i : Nat} (left : CommitmentLoop a i s) (right : CommitmentLoop b i t)
    (rounds : Nat) (within : i + rounds ≤ a.args.commitments.size) :
    observations (commitmentLoopOps rounds) s = observations (commitmentLoopOps rounds) t := by
  induction rounds generalizing s t i with
  | zero => rfl
  | succ n ih =>
    -- Arrange the induction so the first iteration precedes its remaining suffix.
    have front (j : Nat) : commitmentLoopOps (j + 1) = commitmentRoundOps ++ commitmentLoopOps j := by
      induction j with
      | zero => simp [commitmentLoopOps]
      | succ j step =>
        calc
          commitmentLoopOps (j + 2) = commitmentLoopOps (j + 1) ++ commitmentRoundOps := rfl
          _ = commitmentRoundOps ++ (commitmentLoopOps j ++ commitmentRoundOps) := by rw [step, List.append_assoc]
          _ = commitmentRoundOps ++ commitmentLoopOps (j + 1) := rfl
    have inside : i < a.args.commitments.size := by omega
    have other : i < b.args.commitments.size := same.commitments ▸ inside
    have l := run_commitment left inside
    have r := run_commitment right other
    have state (u : CPU) : execute commitmentRoundOps u = commitmentStep u := by
      unfold commitmentRoundOps commitmentStep commitmentCopied commitmentCopyStart commitmentChecked
      simp only [Crypto.Poly1305.RISCV64.execute_append, copy_rounds_exec]
    rw [front, observed_append, observed_append, commitment_round_public same left right inside other, state, state]
    rw [ih l.next r.next (by omega)]

end Crypto.Kzg.CellChallenge.RISCV64
