import Proofs.Ed25519PointAdd.X86Paired
import Proofs.Ed25519PointDouble.X86Paired

namespace Crypto.Ed25519.PointDouble.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView_read byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PointEncode (fields coordinate)
open Crypto.Ed25519.PointEncode.ARM64 (readWords_byte)
open Crypto.X25519.Add.X86_64 (memoryWords)
set_option maxRecDepth 16000
set_option maxHeartbeats 4250000

open Crypto.Ed25519.PublicKey.X86_64 (callerReturn_tracePublic)

private theorem extendProgress {base : Val} {c : Invocation base} {n : Nat}
    (prior : Progress c n) (within : n < 14) {out : Cpu}
    (step : ChildTrace c prior.cpu out ⟨n, within⟩) (indexed : AtIndex c (boundaryOffset (n+1)) out)
    {head : List Event} (run : NativePath base c.auth prior.cpu (head ++ step.events) out)
    (count : head.length = 4) :
    ∃ p : Progress c (n+1), p.events = prior.events ++ (head ++ step.events) := by
  let h : Fin (n+1+1) → Values := Fin.lastCases (values out) prior.history
  refine ⟨⟨out, h, ?_, Fin.lastCases_last .., ?_, indexed, fun p held => (step.keepsSave prior.index p held).trans (prior.saved p held), fun _ => step.status, prior.rights,
    _, prior.execution.append run, ?_⟩, rfl⟩
  · rw [show (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc from rfl]
    exact (Fin.lastCases_castSucc ..).trans prior.start
  · intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · intro range
      have next : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      simp only [h, next, Fin.lastCases_castSucc, Fin.lastCases_last, prior.current]
      exact ⟨step.field, step.keepsValue prior.index⟩
    · intro range
      have next : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      simpa only [h, next, Fin.lastCases_castSucc] using prior.advances j range
  · rw [List.length_append]
    have limit : stageBudget n = 4 + childBound (stage ⟨n, within⟩).operation :=
      dif_pos within
    rw [List.length_append, count, budget, limit]
    exact Nat.add_le_add prior.cost (Nat.add_le_add_left step.bound _)

theorem pairedProgress {base : Val} {c d : Invocation base} (same : SamePublic c d)
    (grantC : ScopedAuthority (borrow base c.cpu) c.auth)
    (grantD : ScopedAuthority (borrow base d.cpu) d.auth)
    (n : Nat) (within : n ≤ 14) :
    ∃ (a : Progress c n) (b : Progress d n), a.events = b.events := by
  induction n with
  | zero =>
    obtain ⟨a, pa, na, ea, ha⟩ := capturePath c grantC
    obtain ⟨b, pb, nb, eb, hb⟩ := capturePath d grantD
    exact ⟨⟨_, fun _ => values (captured c.cpu), rfl, rfl, fun k => k.elim0,
      ea, snapshotKeepsSave c, fun h => (by omega : False).elim, grantC, a, pa, na.le⟩,
      ⟨_, fun _ => values (captured d.cpu), rfl, rfl, fun k => k.elim0,
      eb, snapshotKeepsSave d, fun h => (by omega : False).elim, grantD, b, pb, nb.le⟩,
      ha.trans ((capturePublic same).trans hb.symm)⟩
  | succ n ih =>
    obtain ⟨prior, other, equal⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨s, a, ea, da, sa, na, fa⟩ := nextStage i prior.index grantC
    obtain ⟨t, b, eb, db, sb, nb, fb⟩ := nextStage i other.index grantD
    have common := publicStage same i prior.index other.index
    have dispatch : da = db := fa.trans (common.1.trans fb.symm)
    have child := childPublic prior.index other.index a b common.2
    obtain ⟨lateA, ha⟩ := extendProgress prior i.isLt a ea sa na
    obtain ⟨lateB, hb⟩ := extendProgress other i.isLt b eb sb nb
    exact ⟨lateA, lateB, by rw [ha, hb, equal, dispatch, child]⟩

private theorem pairedResultOne {base : Val} {c : Invocation base} (endOfCalls : Progress c 14)
    {endEvents : List Event}
    (endRun : NativePath base c.auth endOfCalls.cpu endEvents (returned endOfCalls.cpu))
    (count : endEvents.length = 8) :
    NativePath base c.auth c.cpu (endOfCalls.events ++ endEvents) (returned endOfCalls.cpu) ∧
      (endOfCalls.events ++ endEvents).length ≤ 1498 ∧
      SerialResult c (returned endOfCalls.cpu) := by
  let s := endOfCalls.cpu
  have endAt := endOfCalls.index
  have back := endOfCalls.returnTail.effect
  have ran := endOfCalls.execution.append endRun
  have advance (i : Cursor) : Advances endOfCalls.history i :=
    let h := endOfCalls.advances i i.isLt
    ⟨h.1, h.2⟩
  have actual := stages_result endOfCalls.history advance
  have lastIndex : (14 : Fin 15) = Fin.last 14 := rfl
  rw [lastIndex, endOfCalls.current, endOfCalls.start, captureValues c, outputValues, endAt.out] at actual
  have final : output c.cpu (returned s) = output c.cpu s := by unfold output pointAt; rw [back.memory]
  have coords : (fields (output c.cpu (returned s))).point =
      Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point := final.symm ▸ actual
  have proved := layout_result c.inputValid coords
  refine ⟨ran, ?_, ⟨coords, proved.1, proved.2, back.status,
    back.live, back.stack, back.pc, ran.platform, back.saved⟩⟩
  · rw [List.length_append, count]
    have budget14 : budget 14 = 1490 := by decide +kernel
    have compute := endOfCalls.cost
    rw [budget14] at compute
    omega

theorem pairedResult {base : Val} {c d : Invocation base} (same : SamePublic c d)
    (grantC : ScopedAuthority (borrow base c.cpu) c.auth)
    (grantD : ScopedAuthority (borrow base d.cpu) d.auth) :
    ∃ outC outD events, NativePath base c.auth c.cpu events outC ∧ NativePath base d.auth d.cpu events outD ∧
      events.length ≤ 1498 ∧ SerialResult c outC ∧ SerialResult d outD := by
  obtain ⟨a, b, head⟩ := pairedProgress same grantC grantD 14 (by decide)
  let ta := a.returnTail
  let tb := b.returnTail
  obtain ⟨e, pa, ne, ea⟩ := returnTrace ta
  obtain ⟨f, pb, nf, eb⟩ := returnTrace tb
  have pc := ta.pc.trans tb.pc.symm
  have sp := ta.stack.trans ((congrArg (· - 440#64) same.stack).trans tb.stack.symm)
  have last : e = f := ea.trans ((callerReturn_tracePublic 392#64 7 pc sp ta.live tb.live).trans eb.symm)
  obtain ⟨one, count, resultA⟩ := pairedResultOne a pa ne
  obtain ⟨two, _, resultB⟩ := pairedResultOne b pb nf
  rw [← head, ← last] at two
  exact ⟨_, _, _, one, two, count, resultA, resultB⟩

#print axioms pairedResult

end Crypto.Ed25519.PointDouble.X86_64

namespace Crypto.Ed25519.PointAdd.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView_read byteView_read64)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PointEncode (fields coordinate)
open Crypto.Ed25519.PointEncode.ARM64 (readWords_byte)
open Crypto.X25519.Add.X86_64 (memoryWords)
set_option maxRecDepth 16000
set_option maxHeartbeats 4250000

open Crypto.Ed25519.PublicKey.X86_64 (callerReturn_tracePublic)
open Crypto.Ed25519.PointDouble (fromBytes)

private theorem extendProgress {base : Val} {c : Invocation base} {n : Nat}
    (prior : Progress c n) (within : n < 18) {out : Cpu}
    (step : ChildTrace c prior.cpu out ⟨n, within⟩) (indexed : AtIndex c (boundaryOffset (n+1)) out)
    {head : List Event} (run : NativePath base c.auth prior.cpu (head ++ step.events) out)
    (count : head.length = 4) :
    ∃ p : Progress c (n+1), p.events = prior.events ++ (head ++ step.events) := by
  let h : Fin (n+1+1) → Values := Fin.lastCases (values base out) prior.history
  refine ⟨⟨out, h, ?_, Fin.lastCases_last .., ?_, indexed, fun p held => (step.keepsSave prior.index p held).trans (prior.saved p held), fun _ => step.status, prior.rights,
    _, prior.execution.append run, ?_⟩, rfl⟩
  · rw [show (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc from rfl]
    exact (Fin.lastCases_castSucc ..).trans prior.start
  · intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · intro range
      have next : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      simp only [h, next, Fin.lastCases_castSucc, Fin.lastCases_last, prior.current]
      exact ⟨step.field, step.keepsValue prior.index⟩
    · intro range
      have next : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      simpa only [h, next, Fin.lastCases_castSucc] using prior.advances j range
  · rw [List.length_append]
    have limit : stageBudget n = 4 + childBound (stage ⟨n, within⟩).operation :=
      dif_pos within
    rw [List.length_append, count, budget, limit]
    exact Nat.add_le_add prior.cost (Nat.add_le_add_left step.bound _)

theorem pairedProgress {base : Val} {c d : Invocation base} (same : SamePublic c d)
    (grantC : ScopedAuthority (borrow base c.cpu) c.auth)
    (grantD : ScopedAuthority (borrow base d.cpu) d.auth)
    (n : Nat) (within : n ≤ 18) :
    ∃ (a : Progress c n) (b : Progress d n), a.events = b.events := by
  induction n with
  | zero =>
    obtain ⟨a, pa, na, ea, ha⟩ := capturePath c grantC
    obtain ⟨b, pb, nb, eb, hb⟩ := capturePath d grantD
    exact ⟨⟨_, fun _ => values base (captured c.cpu), rfl, rfl, fun k => k.elim0,
      ea, snapshotKeepsSave c, fun h => (by omega : False).elim, grantC, a, pa, na.le⟩,
      ⟨_, fun _ => values base (captured d.cpu), rfl, rfl, fun k => k.elim0,
      eb, snapshotKeepsSave d, fun h => (by omega : False).elim, grantD, b, pb, nb.le⟩,
      ha.trans ((capturePublic same).trans hb.symm)⟩
  | succ n ih =>
    obtain ⟨prior, other, equal⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨s, a, ea, da, sa, na, fa⟩ := nextStage i prior.index grantC
    obtain ⟨t, b, eb, db, sb, nb, fb⟩ := nextStage i other.index grantD
    have common := publicStage same i prior.index other.index
    have dispatch : da = db := fa.trans (common.1.trans fb.symm)
    have child := childPublic prior.index other.index a b common.2
    obtain ⟨lateA, ha⟩ := extendProgress prior i.isLt a ea sa na
    obtain ⟨lateB, hb⟩ := extendProgress other i.isLt b eb sb nb
    exact ⟨lateA, lateB, by rw [ha, hb, equal, dispatch, child]⟩

private theorem pairedResultOne {base : Val} {c : Invocation base} (endOfCalls : Progress c 18)
    {endEvents : List Event}
    (endRun : NativePath base c.auth endOfCalls.cpu endEvents (returned endOfCalls.cpu))
    (count : endEvents.length = 8) :
    NativePath base c.auth c.cpu (endOfCalls.events ++ endEvents) (returned endOfCalls.cpu) ∧
      (endOfCalls.events ++ endEvents).length ≤ 1772 ∧
      SerialResult c (returned endOfCalls.cpu) := by
  let s := endOfCalls.cpu
  have endAt := endOfCalls.index
  have back := endOfCalls.returnTail.effect
  have ran := endOfCalls.execution.append endRun
  have advance (i : Cursor) : Advances endOfCalls.history i :=
    let h := endOfCalls.advances i i.isLt
    ⟨h.1, h.2⟩
  have coefficient : endOfCalls.history 0 .coefficient = Crypto.Ed25519.PublicKey.linkedTwiceCoefficient := by
    rw [endOfCalls.start]
    exact capturedCoefficient c
  have actual := stages_result endOfCalls.history advance coefficient
  have left := captureValues c false
  have right := captureValues c true
  change Crypto.Ed25519.PointAdd.captured (values base (captured c.cpu)) 0 = _ at left
  change Crypto.Ed25519.PointAdd.captured (values base (captured c.cpu)) 128 = _ at right
  have lastIndex : (18 : Fin 19) = Fin.last 18 := rfl
  rw [lastIndex, endOfCalls.current, endOfCalls.start, left, right, outputValues, endAt.out] at actual
  have final : output c.cpu (returned s) = output c.cpu s := by unfold output pointAt; rw [back.memory]
  have coords : (fields (output c.cpu (returned s))).point =
      Crypto.Ed25519.PublicKey.add (fields (input c.cpu)).point (fields (rightInput c.cpu)).point := final.symm ▸ actual
  have proved := layout_result c.inputValid c.rightValid coords
  refine ⟨ran, ?_, ⟨coords, proved.1, proved.2, back.status,
    back.live, back.stack, back.pc, ran.platform, back.saved⟩⟩
  · rw [List.length_append, count]
    have budget18 : budget 18 = 1764 := by decide +kernel
    have compute := endOfCalls.cost
    rw [budget18] at compute
    omega

theorem pairedResult {base : Val} {c d : Invocation base} (same : SamePublic c d)
    (grantC : ScopedAuthority (borrow base c.cpu) c.auth)
    (grantD : ScopedAuthority (borrow base d.cpu) d.auth) :
    ∃ outC outD events, NativePath base c.auth c.cpu events outC ∧ NativePath base d.auth d.cpu events outD ∧
      events.length ≤ 1772 ∧ SerialResult c outC ∧ SerialResult d outD := by
  obtain ⟨a, b, head⟩ := pairedProgress same grantC grantD 18 (by decide)
  let ta := a.returnTail
  let tb := b.returnTail
  obtain ⟨e, pa, ne, ea⟩ := returnTrace ta
  obtain ⟨f, pb, nf, eb⟩ := returnTrace tb
  have pc := ta.pc.trans tb.pc.symm
  have sp := ta.stack.trans ((congrArg (· - 632#64) same.stack).trans tb.stack.symm)
  have last : e = f := ea.trans ((callerReturn_tracePublic 584#64 7 pc sp ta.live tb.live).trans eb.symm)
  obtain ⟨one, count, resultA⟩ := pairedResultOne a pa ne
  obtain ⟨two, _, resultB⟩ := pairedResultOne b pb nf
  rw [← head, ← last] at two
  exact ⟨_, _, _, one, two, count, resultA, resultB⟩

#print axioms pairedResult

end Crypto.Ed25519.PointAdd.X86_64
