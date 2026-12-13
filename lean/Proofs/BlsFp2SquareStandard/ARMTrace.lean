import Proofs.BlsFp2SquareStandard.ARMComplete
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (Replay addImm subImm callerEnter callerLeave reserveLocals reserve_locals
  releaseLocals release_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events restore_code_events
  frameEnterEvents frameReturnEvents enter_code enteredState restoreCode)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

set_option maxRecDepth 19500

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : Arm64.State} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp2SquareStandard.ARM64.layout
  rw [same.input, same.output, same.stack]

private theorem observes {program : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay program s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

private def quiet (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem moves (s : Arm64.State) :
    decodedEvents [move .x19 .x1, move .x20 .x0] s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem entry_events {base : Word} (c : LocalInvocation base) :
    decodedEvents capture c.cpu = frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
      [⟨c.cpu.pc + 28#64, c.cpu.pc + 32#64, c.cpu.sp - 96#64, (layout c.cpu).scratch, []⟩,
       quiet (c.cpu.pc + 32#64) (layout c.cpu).scratch, quiet (c.cpu.pc + 36#64) (layout c.cpu).scratch] := by
  let s := c.cpu
  change decodedEvents (callerEnter 192 ++ [move .x19 .x1, move .x20 .x0]) s = _
  rw [callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.spAligned c.saveAligned (frame_write c), enter_code _ _ c.spAligned c.saveAligned (frame_write c)]
  have reserve (q : Arm64.State) :
      instructionObservation (subImm .sp .sp 192) q = ⟨q.pc, q.pc + 4#64, q.sp, q.sp - 192#64, []⟩ := by
    change InstructionObservation.mk q.pc
      (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 192) q).pc q.sp
      (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 192) q).sp (dataAccesses (subImm .sp .sp 192) q) = _
    rw [reserve_locals]
    rfl
  change _ ++ (instructionObservation (subImm .sp .sp 192) (enteredState s 96#64) ::
    decodedEvents [move .x19 .x1, move .x20 .x0]
      (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 192) (enteredState s 96#64))) = _
  rw [reserve, reserve_locals, moves]
  simp [s, enteredState, reserveLocals, layout, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub]

private theorem arg_events (site : Site) (s : Arm64.State) :
    decodedEvents (arguments site) s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp, quiet (s.pc + 8#64) s.sp] := by
  cases site <;> simp (config := {decide := true}) [arguments, Site.arguments, addressBase, offset, quiet,
    decodedEvents, instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem leaf_public {base : Word} (op : Operation) {s t x y : Arm64.State}
    {e f : List InstructionObservation}
    (a : Replay ((opImage op).program base) s (leafCode op) e x)
    (b : Replay ((opImage op).program base) t (leafCode op) f y)
    (same : PublicRegisters ([0,1,2,30] : List (BitVec 5)) s t) : e = f := by
  cases op
  · exact Crypto.BlsFpAdd.ARM64.Standard.public_trace a b same
  · exact Crypto.BlsFpSub.ARM64.Standard.public_trace a b same
  · exact Crypto.BlsFpMul.ARM64.StandardPublic.public_trace a b same

private theorem phase_public {base : Word} {s t curr next : Arm64.State} (site : Site)
    (same : SamePublic s t) (pa : Pointers s curr) (pb : Pointers t next)
    (ca : curr.pc = base + BitVec.ofNat 64 (setupOffset site))
    (cb : next.pc = base + BitVec.ofNat 64 (setupOffset site))
    {a b : List InstructionObservation} (traceA : SiteRun base site curr a) (traceB : SiteRun base site next b) :
    a = b := by
  obtain ⟨hA, tA, argsA, leafA, rfl⟩ := traceA.spec
  obtain ⟨hB, tB, argsB, leafB, rfl⟩ := traceB.spec
  have sp : curr.sp = next.sp := by rw [pa.scratch, pb.scratch, same.layout]
  have pc : curr.pc = next.pc := ca.trans cb.symm
  have args : hA = hB := by rw [observes argsA, observes argsB, arg_events, arg_events, pc, sp]
  have spArgs (q : Arm64.State) :
      (stateArgs site q).sp = q.sp := by
    have sameSP : (entered site q).sp = (stateArgs site q).sp := by
      rw [entered, call, Crypto.Poly1305.ARM64.call_state]
      rfl
    exact sameSP.symm.trans (enter_effect site q).sp
  have called := call_observation_public (s := stateArgs site curr) (t := stateArgs site next)
    (BitVec.ofInt 64 (site.op.armDelta - site.armOffset))
    ((call_pc base site ca).trans (call_pc base site cb).symm)
    ((spArgs curr).trans (sp.trans (spArgs next).symm))
  have entryA := enter_effect site curr
  have entryB := enter_effect site next
  have equalPtr (slot : Slot) : resolved curr slot = resolved next slot := by rw [pa.resolve, pb.resolve, same.layout]
  have pointers : PublicRegisters ([0,1,2,30] : List (BitVec 5)) (entered site curr) (entered site next) := by
    have jA := call_link base site ca
    have jB := call_link base site cb
    refine ⟨jA.1.trans jB.1.symm, entryA.sp.trans (sp.trans entryB.sp.symm), ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact entryA.left.trans ((equalPtr _).trans entryB.left.symm)
    · exact entryA.right.trans ((equalPtr _).trans entryB.right.symm)
    · exact entryA.output.trans ((equalPtr _).trans entryB.output.symm)
    · exact jA.2.trans jB.2.symm
  have leaf := leaf_public site.op leafA leafB pointers
  simp only [args, leaf, call, called]

theorem body_public {base : Word} (a b : LocalInvocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (one : BodyRun base a.cpu e) (two : BodyRun base b.cpu f) :
    e = f := by
  obtain ⟨hA, aA, bA, cA, dA, eA, startA, firstA, secondA, crossA, realA, imagA, rfl⟩ := one.spec
  obtain ⟨hB, aB, bB, cB, dB, eB, startB, firstB, secondB, crossB, realB, imagB, rfl⟩ := two.spec
  obtain ⟨_, _, ⟨dataA⟩, _⟩ := run_body a
  obtain ⟨_, _, ⟨dataB⟩, _⟩ := run_body b
  have initA := captured_facts a
  have initB := captured_facts b
  have entry : hA = hB := by
    rw [observes startA, observes startB, entry_events, entry_events, same.pc, same.stack, same.layout]
  have first := phase_public .sum same initA.pointers initB.pointers
    (by rw [initA.pc, a.pc]; rfl) (by rw [initB.pc, b.pc]; rfl) firstA firstB
  have second := phase_public .difference same dataA.sum.pointers dataB.sum.pointers dataA.sum.pc dataB.sum.pc secondA secondB
  have cross := phase_public .cross same dataA.difference.pointers dataB.difference.pointers dataA.difference.pc dataB.difference.pc crossA crossB
  have real := phase_public .real same dataA.cross.pointers dataB.cross.pointers dataA.cross.pc dataB.cross.pc realA realB
  have imaginary := phase_public .imaginary same dataA.real.pointers dataB.real.pointers dataA.real.pc dataB.real.pc imagA imagB
  rw [entry, first, second, cross, real, imaginary]

private theorem return_events_at (base : Word) (state : Arm64.State)
    (stack restored link : Word)
    (pc : state.pc = base + 120#64) (sp : state.sp = stack)
    (released : (releaseLocals state 192).sp = restored)
    (aligned : (releaseLocals state 192).spAligned = true)
    (permits : ∀ i : Fin 12, (releaseLocals state 192).mem.canRead
      ((releaseLocals state 192).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (returnByte : (releaseLocals state 192).mem.read64 ((releaseLocals state 192).sp + 8#64) = link) :
    decodedEvents (callerLeave 192) state =
      [⟨base + 120#64, base + 124#64, stack, restored, []⟩] ++
      frameReturnEvents (base + 124#64) restored 96#64 link := by
  have advanced : (releaseLocals state 192).pc = base + 124#64 := by
    change state.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have seen := restore_code_events (releaseLocals state 192) 96#64 aligned permits
  rw [returnByte, released, advanced] at seen
  rw [callerLeave, decodedEvents]
  change instructionObservation (addImm .sp .sp 192) state ::
    decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 192) state) = _
  rw [release_locals, seen]
  have step : instructionObservation (addImm .sp .sp 192) state =
      ⟨base + 120#64, base + 124#64, stack, restored, []⟩ := by
    change InstructionObservation.mk state.pc
      (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 192) state).pc state.sp
      (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 192) state).sp [] = _
    rw [release_locals, pc, advanced, sp, released]
  rw [step]
  rfl

private theorem saved_events (base : Word) (initial ready : Arm64.State) (scratch : Word)
    (start : ready.pc = base + 120#64) (stack : ready.sp = scratch)
    (released : (releaseLocals ready 192).sp = initial.sp - 96#64)
    (saveAligned : (initial.sp - 96#64) &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, ready.mem.canRead
      ((releaseLocals ready 192).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (restoresLink : ready.mem.read64 (initial.sp - 96#64 + 8#64) = initial.readReg64 .lr) :
    decodedEvents (callerLeave 192) ready =
      [⟨base + 120#64, base + 124#64, scratch, initial.sp - 96#64, []⟩] ++
      frameReturnEvents (base + 124#64) (initial.sp - 96#64) 96#64 (initial.readReg64 .lr) := by
  have aligned : (releaseLocals ready 192).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [released, saveAligned]
    rfl
  have link : (releaseLocals ready 192).mem.read64 ((releaseLocals ready 192).sp + 8#64) =
      initial.readReg64 .lr := by
    rw [released]
    exact restoresLink
  exact return_events_at base ready scratch _ _ start stack released aligned readable link

attribute [local irreducible] afterBody resultState in
set_option maxHeartbeats 3700000 in
private theorem return_events {base : Word} (c : LocalInvocation base) (b : Body c) :
    decodedEvents (callerLeave 192) (afterBody c.cpu) =
      [⟨base + 120#64, base + 124#64, (layout c.cpu).scratch, c.cpu.sp - 96#64, []⟩] ++
      frameReturnEvents (base + 124#64) (c.cpu.sp - 96#64) 96#64 (c.cpu.readReg64 .lr) := by
  have released : (releaseLocals (afterBody c.cpu) 192).sp = c.cpu.sp - 96#64 := by
    change (afterBody c.cpu).sp + 192#64 = _
    rw [b.imaginary.pointers.scratch]
    change c.cpu.sp - 288#64 + 192#64 = c.cpu.sp - 96#64
    bv_omega
  apply saved_events base c.cpu (afterBody c.cpu) (layout c.cpu).scratch
    b.imaginary.pc b.imaginary.pointers.scratch released c.saveAligned
  · intro i
    rw [released]
    apply b.imaginary.context.readable
    rw [← frame_eq]
    exact caller_region_read _ _ (save_valid c) (fun p h => c.readStack p (saved_inside c p h)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  · exact saved_bytes c b 1

theorem public_trace {base : Word} (a b : LocalInvocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (one : CallRun base a.cpu e) (two : CallRun base b.cpu f) :
    e = f := by
  obtain ⟨p, r, bodyA, finishA, rfl⟩ := one.spec
  obtain ⟨q, s, bodyB, finishB, rfl⟩ := two.spec
  obtain ⟨_, _, ⟨dataA⟩, _⟩ := run_body a
  obtain ⟨_, _, ⟨dataB⟩, _⟩ := run_body b
  rw [body_public a b same bodyA bodyB, observes finishA, observes finishB, return_events a dataA,
    return_events b dataB, same.layout, same.stack, same.link]

end Crypto.BlsFp2SquareStandard.ARM64
