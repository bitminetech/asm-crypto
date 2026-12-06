import Proofs.KzgCellChallenge.X86TranscriptPublic
import Proofs.KzgCellChallenge.X86Schedule
import Proofs.KzgChallenge.X86PublicLocal

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.X86_64 (Event SameContext same_call_events)
open Crypto.HMACSHA256.X86_64 (rangeEvents frame_return_events)
open Crypto.Kzg.Challenge.X86_64 (move_q)

theorem common_digest {image : Image} {base : Val} {a b : Invocation image base}
    (same : SamePublic a b) :
    (a.args.digest (a.cpu.regs.get .rdx)).base = (b.args.digest (b.cpu.regs.get .rdx)).base := by
  change a.cpu.regs.get .rdx + BitVec.ofNat 64 (inputExtent a.args.commitments.size a.args.entries.size) =
    b.cpu.regs.get .rdx + BitVec.ofNat 64 (inputExtent b.args.commitments.size b.args.entries.size)
  rw [same.work, same.commitments, same.entries]

theorem call_events_public (image : Image) (hash : Bool) {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (sl : s.ms = none) (tl : t.ms = none) :
    eventsFor (callMoves hash) s ++ callEvents image hash (callPrepared hash s) =
      eventsFor (callMoves hash) t ++ callEvents image hash (callPrepared hash t) := by
  have prep : eventsFor (callMoves hash) s = eventsFor (callMoves hash) t := by
    cases hash <;> simp only [callMoves, Bool.false_eq_true, if_false, if_true, List.nil_append, List.cons_append, eventsFor]
    all_goals simp (disch := first | exact sl | exact tl) only [move_q]
    all_goals simp [observes, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, pc]
  rw [prep, call_prepared_effect hash s sl, call_prepared_effect hash t tl]
  cases hash <;> simp (config := {decide := true}) [callEvents, callBank, Regs.get_set_ne, pc, sp]

theorem whole_public {image : Image} {base : Val} {a b : FullInvocation image base}
    (same : SamePublic a.toInvocation b.toInvocation)
    {head shEdge sha edge body leave head' shEdge' sha' edge' body' leave' : List Event}
    {ready inner hashed returned out ready' inner' hashed' returned' out' : Cpu}
    (w : WorkspaceTrace a.toInvocation head) (w' : WorkspaceTrace b.toInvocation head')
    (wa : TranscriptReady a.toInvocation ready) (wb : TranscriptReady b.toInvocation ready')
    (h : NativeHashLinked a.toInvocation ready inner hashed shEdge sha)
    (h' : NativeHashLinked b.toInvocation ready' inner' hashed' shEdge' sha')
    {ca cb : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath a h ca edge body returned) (d' : DigestPath b h' cb edge' body' returned')
    (f : Finish a returned out leave) (f' : Finish b returned' out' leave') :
    (head ++ shEdge) ++ sha ++ edge ++ body ++ leave = (head' ++ shEdge') ++ sha' ++ edge' ++ body' ++ leave' := by
  have workspace := workspace_public same w w'
  have headSP : ready.regs.get .rsp = ready'.regs.get .rsp := by rw [wa.stack, wb.stack, same.stack]
  have headEq : shEdge = shEdge' := h.shape.trans
    ((call_events_public image true (wa.pc.trans wb.pc.symm) headSP wa.live wb.live).trans h'.shape.symm)
  have hash : sha = sha' := by
    apply h.path.publicTrace.trans
    refine (same_call_events ?_).trans h'.path.publicTrace.symm
    refine ⟨h.abi.input.trans (same.work.trans h'.abi.input.symm),
      h.abi.output.trans ((common_digest same).trans h'.abi.output.symm),
      by rw [h.abi.stack, h'.abi.stack, same.stack], h.link.trans h'.link.symm, rfl, ?_⟩
    · change (message a.args.commitments a.args.entries).bytes.size =
        (message b.args.commitments b.args.entries).bytes.size
      rw [message_size, message_size, same.commitments, same.entries]
  have hashSP : hashed.regs.get .rsp = hashed'.regs.get .rsp := by rw [h.stack, h'.stack, same.stack]
  have edgeEq : edge = edge' := d.shape.trans
    ((call_events_public image false (h.returned.trans h'.returned.symm) hashSP h.path.result.live
      h'.path.result.live).trans d'.shape.symm)
  have digest : body = body' := by
    apply Crypto.Kzg.Challenge.X86_64.Digest.observations_equal d.native d'.native
    refine ⟨?_, ?_, ?_, d.returnSlot.trans d'.returnSlot.symm⟩
    · change ca.cpu.regs.get .rsp = cb.cpu.regs.get .rsp
      rw [d.abi.stack, d'.abi.stack, same.stack]
    · change ca.cpu.regs.get .rsi = cb.cpu.regs.get .rsi
      exact d.abi.input.trans ((common_digest same).trans d'.abi.input.symm)
    · change ca.cpu.regs.get .rdi = cb.cpu.regs.get .rdi
      exact d.abi.output.trans (same.result.trans d'.abi.output.symm)
  have sp : returned.regs.get .rsp = returned'.regs.get .rsp := by rw [d.stack, d'.stack, same.stack]
  have tail : leave = leave' := by
    rw [f.shape, f'.shape]
    change rangeEvents (Crypto.HMACSHA256.X86_64.returnCode
      (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).locals (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).allocLength)
      returned = rangeEvents (Crypto.HMACSHA256.X86_64.returnCode
        (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).locals (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).allocLength) returned'
    rw [frame_return_events .key _ d.live, frame_return_events .key _ d'.live, d.returned, d'.returned, sp]
  rw [workspace, headEq, hash, edgeEq, digest, tail]

end Crypto.Kzg.CellChallenge.X86_64
