import Proofs.KzgCellChallenge.X86RecordPublic
import Proofs.KzgCellChallenge.X86Transcript

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (rangeEvents frame_prologue_events entered_frame_pc entered_frame_register
  entered_frame_live saveCode)

theorem prepare_public {image : Image} {base : Val} {a b : Invocation image base} (same : SamePublic a b) :
    prepareEvents a.cpu = prepareEvents b.cpu := by
  have prologue : eventsFor (saveCode .key) a.cpu = eventsFor (saveCode .key) b.cpu := by
    change rangeEvents (saveCode .key) a.cpu = rangeEvents (saveCode .key) b.cpu
    rw [frame_prologue_events _ _ a.live, frame_prologue_events _ _ b.live, a.pc, b.pc, same.stack]
  have lfa := (entered_frame_live .key a.cpu).trans a.live
  have lfb := (entered_frame_live .key b.cpu).trans b.live
  have pf : (framed a.cpu).rip = (framed b.cpu).rip := by simp only [framed, entered_frame_pc, a.pc, b.pc]
  have request : (framed a.cpu).regs.get .rsi = (framed b.cpu).regs.get .rsi := by
    simp only [framed, entered_frame_register _ _ .rsi (by decide), a.requestAddress, b.requestAddress, same.request]
  have args := arguments_events_public pf request lfa lfb
  have pcA (c : Invocation image base) : (countLoaded c.cpu).rip = (framed c.cpu).rip + 17#64 := by
    change (run arguments (framed c.cpu)).rip = _
    have lc : (framed c.cpu).ms = none := (entered_frame_live .key c.cpu).trans c.live
    rw [arguments_effect (framed c.cpu) lc]
    rfl
  have pa : (countLoaded a.cpu).rip = (countLoaded b.cpu).rip := by rw [pcA a, pcA b, pf]
  have ca := counts_loaded a
  have cb := counts_loaded b
  have counts := counts_events_public pa ca.live cb.live
  have ps : (sized a.cpu).rip = (sized b.cpu).rip := by
    change (run countCode (countLoaded a.cpu)).rip = (run countCode (countLoaded b.cpu)).rip
    rw [(arithmetic _ ca.live).pc, (arithmetic _ cb.live).pc, pa]
  have sa := sized_args a
  have sb := sized_args b
  have stores := stores_events_public ps (sa.work.trans (same.work.trans sb.work.symm)) sa.live sb.live
  have ha := metadata_state a
  have hb := metadata_state b
  have pp := (metadata_pc a).trans (metadata_pc b).symm
  have wd := ha.work.trans (same.work.trans hb.work.symm)
  have domain := domain_events_public pp wd ha.live hb.live
  have hd (c : Invocation image base) (h : (headerStart c.cpu).ms = none) :
      eventsFor (domainCode.take 8) (headerStart c.cpu) ++ eventsFor (domainCode.drop 8) (fixedHeader c.cpu) =
      eventsFor domainCode (headerStart c.cpu) := by
    have body : domainCode.take 8 ++ domainCode.drop 8 = domainCode := List.take_append_drop 8 domainCode
    have fixed : run (domainCode.take 8) (headerStart c.cpu) = fixedHeader c.cpu :=
      prefix_fixed (headerStart c.cpu) h
    rw [← fixed, ← events_append, body]
  have seed : (fullHeader a.cpu).rip = (fullHeader b.cpu).rip :=
    congrArg (fun p => p + 54#64 + 22#64) pp
  unfold prepareEvents
  simp only [List.append_assoc, prologue, args, counts, stores]
  have done := (hd a ha.live).trans (domain.trans (hd b hb.live).symm)
  simpa only [List.append_assoc] using congrArg
    (fun e => eventsFor (saveCode .key) b.cpu ++ eventsFor arguments (framed b.cpu) ++
      eventsFor countCode (countLoaded b.cpu) ++ eventsFor countStores (sized b.cpu) ++ e)
    (congrArg₂ List.append done (seed_events_public seed ha.live hb.live))

theorem commitments_public {image : Image} {base : Val} {a b : Invocation image base} (same : SamePublic a b)
    {i n : Nat} {s t u v : Cpu} {xs ys : List Event}
    (left : CommitmentsTrace a i n s u xs) (right : CommitmentsTrace b i n t v ys) : xs = ys := by
  induction left generalizing v ys with
  | nil => cases right; rfl
  | snoc past state info ih =>
    cases right with
    | snoc other next details =>
      exact congrArg₂ List.append (ih other) (commitment_events_public same state next info details)

theorem records_public {image : Image} {base : Val} {a b : Invocation image base} (same : SamePublic a b)
    {i n : Nat} {s t u v : Cpu} {xs ys : List Event}
    (left : RecordsTrace a i n s u xs) (right : RecordsTrace b i n t v ys) : xs = ys := by
  induction left generalizing v ys with
  | nil => cases right; rfl
  | snoc past state shape ih =>
    cases right with
    | snoc other next details =>
      exact congrArg₂ List.append (ih other) (record_round_public same state next shape details)

theorem workspace_public {image : Image} {base : Val} {a b : Invocation image base} (same : SamePublic a b)
    {xs ys : List Event} (left : WorkspaceTrace a xs) (right : WorkspaceTrace b ys) : xs = ys := by
  obtain ⟨u, s, m, n, lc, auxA, lr, endA, eqA⟩ := left.phases
  obtain ⟨v, t, m', n', rc, auxB, rr, endB, eqB⟩ := right.phases
  have cPub := commitments_public same lc (same.commitments.symm ▸ rc)
  have rPub := records_public same lr (same.entries.symm ▸ rr)
  have start := guard_events_public .commitments (auxA.pc.trans auxB.pc.symm) auxA.live auxB.live
  have pA : (commitGuard u).rip = base + 179#64 := by
    simpa only [if_pos rfl] using (commitment_guard_effect auxA (Nat.le_refl _)).1
  have pB : (commitGuard v).rip = base + 179#64 := by
    simpa only [if_pos rfl] using (commitment_guard_effect auxB (Nat.le_refl _)).1
  have reset := reset_events_public (pA.trans pB.symm)
  have tail := guard_events_public .records (endA.pc.trans endB.pc.symm) endA.live endB.live
  rw [eqA, eqB, prepare_public same, cPub, rPub, start, reset, tail]

end Crypto.Kzg.CellChallenge.X86_64
