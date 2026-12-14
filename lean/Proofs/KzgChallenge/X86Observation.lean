import Proofs.KzgChallenge.X86PublicLocal
import Proofs.KzgChallenge.X86Schedule

namespace Crypto.Kzg.Challenge.X86_64

open X86
open Crypto.X86_64 (Event SameContext)
open Crypto.HMACSHA256.X86_64 (entered_frame_register entered_frame_pc entered_frame_live
  frame_prologue_events frame_return_events copyEvents)

structure SamePublic {image : Image} {base : Val} (a b : FullInvocation image base) : Prop where
  result : a.cpu.regs.get .rcx = b.cpu.regs.get .rcx
  blob : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  commitment : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  work : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

private theorem prefix_public {image : Image} {base : Val} {a b : FullInvocation image base}
    (p : SamePublic a b) : preludeEvents a.cpu = preludeEvents b.cpu := by
  have pc := a.pc.trans b.pc.symm
  have al : (framed a.cpu).ms = none := (entered_frame_live .key a.cpu).trans a.live
  have bl : (framed b.cpu).ms = none := (entered_frame_live .key b.cpu).trans b.live
  have framePC : (framed a.cpu).rip = (framed b.cpu).rip := by
    simp only [framed, entered_frame_pc, pc]
  have frameWork : (framed a.cpu).regs.get .rdx = (framed b.cpu).regs.get .rdx :=
    (entered_frame_register .key a.cpu .rdx (by decide)).trans
      (p.work.trans (entered_frame_register .key b.cpu .rdx (by decide)).symm)
  have domainPC : (annotated a.cpu).rip = (annotated b.cpu).rip := by simp only [annotated_pc, pc]
  have domainWork := (annotated_regs a.cpu).2.2.2.trans ((congrArg (· + 8#64) p.work).trans (annotated_regs b.cpu).2.2.2.symm)
  have argsPC : (prefixed a.cpu).rip = (prefixed b.cpu).rip := congrArg (· + 44#64) domainPC
  unfold preludeEvents
  rw [frame_prologue_events _ _ a.live, frame_prologue_events _ _ b.live, pc, p.stack,
    guard_public (framed a.cpu) (framed b.cpu) al bl framePC frameWork,
    metadata_public (passed (framed a.cpu)) (passed (framed b.cpu)) al bl (congrArg (· + 13#64) framePC) frameWork, domain_public (annotated a.cpu) (annotated b.cpu) al bl domainPC domainWork,
    blob_arguments_public (prefixed a.cpu) (prefixed b.cpu) al bl argsPC]

attribute [local irreducible] copyEvents

private theorem workspace_public {image : Image} {base : Val} {a b : FullInvocation image base}
    (p : SamePublic a b) {l r : List Event} {s t : Cpu}
    (one : WorkspacePath a.toInvocation l s) (two : WorkspacePath b.toInvocation r t) : l = r := by
  obtain ⟨before, copied, left⟩ := one.shape
  obtain ⟨other, copied', right⟩ := two.shape
  have initialA := blob_cursor a.cpu
  have initialB := blob_cursor b.cpu
  have nextA := commitment_cursor copied
  have nextB := commitment_cursor copied'
  have pc : before.rip = other.rip := by rw [copied.next, copied'.next, initialA.2.2.2, initialB.2.2.2, a.pc, b.pc]
  have nextPC : (readyCommitment before).rip = (readyCommitment other).rip := congrArg (· + 8#64) pc
  simp only [left, right, observedCopy, prefix_public p, initialA.1, initialB.1, initialA.2.1, initialB.2.1,
    initialA.2.2.2, initialB.2.2.2, a.pc, b.pc, p.blob, scratchData, p.work, p.commitment, nextA.1, nextB.1,
    nextA.2.1, nextB.2.1, nextPC, commitment_arguments_public _ _ copied.live copied'.live pc]

private theorem wrapper_call_public (image : Image) (hash : Bool) (r : GPR) (a b : Cpu)
    (al : a.ms = none) (bl : b.ms = none) (pc : a.rip = b.rip) (sp : a.regs.get .rsp = b.regs.get .rsp) :
    callEvents image hash (X86.run (calleeArguments r) a) =
      callEvents image hash (X86.run (calleeArguments r) b) := by
  rw [callee_argument_effect _ _ al, callee_argument_effect _ _ bl]
  simp (config := {decide := true}) [callEvents, Regs.get_set_ne, pc, sp]

private theorem digest_call_public (image : Image) (a b : Cpu)
    (al : a.ms = none) (bl : b.ms = none) (pc : a.rip = b.rip) (sp : a.regs.get .rsp = b.regs.get .rsp) :
    callEvents image false (X86.run digestArguments a) =
      callEvents image false (X86.run digestArguments b) := by
  rw [digest_argument_effect _ al, digest_argument_effect _ bl]
  simp (config := {decide := true}) [callEvents, Regs.get_set_ne, pc, sp]

theorem same_observations {image : Image} {base : Val} {a b : FullInvocation image base} (p : SamePublic a b)
    {start sha edge body leave start' sha' edge' body' leave' : List Event}
    {ready inner hashed returned out ready' inner' hashed' returned' out' : Cpu}
    (h : HashPath a.toInvocation start sha ready inner hashed)
    (h' : HashPath b.toInvocation start' sha' ready' inner' hashed')
    {c c' : Digest.ChildInvocation (callTarget image base false)}
    (d : DigestPath a h c edge body returned) (d' : DigestPath b h' c' edge' body' returned')
    (f : Finish a returned out leave) (f' : Finish b returned' out' leave') :
    start ++ sha ++ edge ++ body ++ leave = start' ++ sha' ++ edge' ++ body' ++ leave' := by
  obtain ⟨work, w, hw⟩ := h.shape
  obtain ⟨other, w', hw'⟩ := h'.shape
  have headPC := w.pc.trans w'.pc.symm
  have headSP : ready.regs.get .rsp = ready'.regs.get .rsp := by rw [w.stack, w'.stack, p.stack]
  have head : start = start' := by
    rw [hw, hw', workspace_public p w w', callee_arguments_public _ _ _ w.live w'.live headPC,
      wrapper_call_public _ _ _ _ _ w.live w'.live headPC headSP]
  have hash : sha = sha' := by
    apply HashRun.public h.hashRun h'.hashRun
    refine ⟨by rw [h.abi.input, h'.abi.input, scratchData, scratchData, p.work], by rw [h.abi.output, h'.abi.output, scratchData, scratchData, p.work],
      by rw [h.abi.stack, h'.abi.stack, p.stack], h.returnSlot.trans h'.returnSlot.symm, rfl, ?_⟩
    rw [message_size, message_size]
  have digestPC := h.returns.trans h'.returns.symm
  have digestSP : hashed.regs.get .rsp = hashed'.regs.get .rsp := by rw [h.stack, h'.stack, p.stack]
  have call : edge = edge' := by
    rw [d.shape, d'.shape, digest_arguments_public _ _ h.live h'.live digestPC,
      digest_call_public _ _ _ h.live h'.live digestPC digestSP]
  have digest : body = body' := by
    apply Digest.observations_equal d.native d'.native
    refine ⟨?_, ?_, ?_, d.returnSlot.trans d'.returnSlot.symm⟩
    · change c.cpu.regs.get .rsp = c'.cpu.regs.get .rsp
      rw [d.abi.stack, d'.abi.stack, p.stack]
    · change c.cpu.regs.get .rdi = c'.cpu.regs.get .rdi
      rw [d.abi.input, d'.abi.input, scratchData, scratchData, p.work]
    · change c.cpu.regs.get .rsi = c'.cpu.regs.get .rsi
      rw [d.abi.output, d'.abi.output, p.result]
  have endSP : returned.regs.get .rsp = returned'.regs.get .rsp := by rw [d.stack, d'.stack, p.stack]
  have tail : leave = leave' := by
    rw [f.shape, f'.shape, releaseEvents, releaseEvents, return_decoded]
    have skip : Crypto.HMACSHA256.X86_64.rangeEvents skipShort returned =
        Crypto.HMACSHA256.X86_64.rangeEvents skipShort returned' := by
      simp [skipShort, Crypto.HMACSHA256.X86_64.rangeEvents, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, d.returned, d'.returned]
    rw [skip]
    apply congrArg (List.append _)
    change Crypto.HMACSHA256.X86_64.rangeEvents
      (Crypto.HMACSHA256.X86_64.returnCode (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).locals
        (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).allocLength) (afterJump returned) =
      Crypto.HMACSHA256.X86_64.rangeEvents
        (Crypto.HMACSHA256.X86_64.returnCode (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).locals
          (.key : Crypto.HMACSHA256.X86_64.HmacRoutine).allocLength) (afterJump returned')
    rw [frame_return_events .key (afterJump returned) d.live, frame_return_events .key (afterJump returned') d'.live]
    simp only [afterJump, d.returned, d'.returned, endSP]
  rw [head, hash, call, digest, tail]

end Crypto.Kzg.Challenge.X86_64
