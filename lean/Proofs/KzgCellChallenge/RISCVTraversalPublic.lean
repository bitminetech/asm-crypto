import Proofs.KzgCellChallenge.RISCVRecordPublic

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op Replay observations execute execute_append loaded CodeGrants DataGrants dataEvents data_grants_of_events fragment_replay)

theorem replay_out {chunks : List (Array UInt8)} {base : Addr} {s t : CPU} {ops : List Op}
    {seen} (path : Replay chunks base s ops seen t) : execute ops s = t := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

private theorem guard_permissions (s : CPU) : DataGrants Loop.records.guard s := by
  apply data_grants_of_events
  simp [Loop.guard, dataEvents, scalar, liftInstruction, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

theorem record_turn_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU} {i : Nat} (left : RecordLoop a i s) (right : RecordLoop b i t)
    (ai : i < a.args.entries.size) (bi : i < b.args.entries.size)
    (lc : loaded image.chunks base s) (lg : CodeGrants image.chunks base s)
    (rc : loaded image.chunks base t) (rg : CodeGrants image.chunks base t) :
    observations recordTurnOps s = observations recordTurnOps t := by
  let x := recordChecked s
  let y := recordChecked t
  let j : Fin a.args.entries.size := ⟨i, ai⟩
  let k : Fin b.args.entries.size := ⟨i, bi⟩
  have la := record_guard left (by omega)
  have lb := record_guard right (by omega)
  have lx : RecordArgs a j x := ⟨la.2.1.symm ▸ left.view,
    (la.2.2 _).trans left.request, (la.2.2 _).trans left.index, (la.2.2 _).trans left.dest⟩
  have ry : RecordArgs b k y := ⟨lb.2.1.symm ▸ right.view,
    (lb.2.2 _).trans right.request, (lb.2.2 _).trans right.index, (lb.2.2 _).trans right.dest⟩
  have xp : x.pc = base + 308#64 := by
    rw [show x.pc = _ from la.1, if_neg (by omega)]
  have yp : y.pc = base + 308#64 := by
    rw [show y.pc = _ from lb.1, if_neg (by omega)]
  obtain ⟨_, lp⟩ := fragment_replay (exact_control image .records).1 left.pc lc lg (guard_permissions s)
  obtain ⟨_, rp⟩ := fragment_replay (exact_control image .records).1 right.pc rc rg (guard_permissions t)
  obtain ⟨cx, gx⟩ := lp.keeps_code lc lg
  obtain ⟨cy, gy⟩ := rp.keeps_code rc rg
  obtain ⟨_, bx, ax⟩ := record_body lx xp cx gx
  obtain ⟨_, by', ay⟩ := record_body ry yp cy gy
  have head := guard_public .records (left.pc.trans right.pc.symm) (left.index.trans right.index.symm)
    (left.limit.trans ((congrArg (BitVec.ofNat 64) same.entries).trans right.limit.symm))
  have body := record_body_public same j k rfl lx ry ax ay (xp.trans yp.symm)
  have tail := back_public .records (ax.pc.trans ay.pc.symm)
  have outX : execute recordBodyOps x = recordFinished x := replay_out bx
  have outY : execute recordBodyOps y = recordFinished y := replay_out by'
  unfold recordTurnOps
  simp only [observed_append, execute_append]
  change (observations Loop.records.guard s ++ observations recordBodyOps x) ++
      observations Loop.records.back (execute recordBodyOps x) =
    (observations Loop.records.guard t ++ observations recordBodyOps y) ++
      observations Loop.records.back (execute recordBodyOps y)
  rw [outX, outY, head, body, tail]

theorem record_traversal_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t : CPU} {i : Nat} (left : RecordLoop a i s) (right : RecordLoop b i t)
    (lc : loaded image.chunks base s) (lg : CodeGrants image.chunks base s)
    (rc : loaded image.chunks base t) (rg : CodeGrants image.chunks base t)
    (rounds : Nat) (within : i + rounds ≤ a.args.entries.size) :
    observations (recordLoopOps rounds) s = observations (recordLoopOps rounds) t := by
  induction rounds with
  | zero => rfl
  | succ n ih =>
    have rightFits : i + n ≤ b.args.entries.size := by rw [← same.entries]; omega
    obtain ⟨x, _, px, atX, _⟩ := replay_records left lc lg n (by omega)
    obtain ⟨y, _, py, atY, _⟩ := replay_records right rc rg n rightFits
    obtain ⟨cx, gx⟩ := px.keeps_code lc lg
    obtain ⟨cy, gy⟩ := py.keeps_code rc rg
    have under : i + n < b.args.entries.size := by rw [← same.entries]; omega
    have rear := record_turn_public same atX atY (by omega) under cx gx cy gy
    simp only [recordLoopOps, observed_append, replay_out px, replay_out py, ih (by omega), rear]

end Crypto.Kzg.CellChallenge.RISCV64
