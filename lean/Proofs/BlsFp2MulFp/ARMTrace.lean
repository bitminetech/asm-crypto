import Proofs.BlsFp2MulFp.ARMComplete
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp2MulFp.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (Replay addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events restore_code_events
  frameEnterEvents frameReturnEvents enter_code enteredState saveCode restoreCode)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

set_option maxRecDepth 19500

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  input : s.readReg64 .x1 = t.readReg64 .x1
  output : s.readReg64 .x0 = t.readReg64 .x0
  scalar : s.readReg64 .x2 = t.readReg64 .x2
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : Arm64.State} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp2MulFp.ARM64.layout
  rw [same.input, same.output, same.scalar, same.stack]

private theorem observes {program : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay program s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

private def quiet (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem moves (s : Arm64.State) :
    decodedEvents [move .x19 .x0, move .x20 .x1, move .x21 .x2] s =
      [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp, quiet (s.pc + 8#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem entry_events {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
      [quiet (c.cpu.pc + 28#64) (c.cpu.sp - 96#64), quiet (c.cpu.pc + 32#64) (c.cpu.sp - 96#64),
       quiet (c.cpu.pc + 36#64) (c.cpu.sp - 96#64)] := by
  rw [capture, decodedEvents_append, save_code_events _ _ c.spAligned c.saveAligned (frame_write c),
    enter_code _ _ c.spAligned c.saveAligned (frame_write c), moves]
  simp [enteredState, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.write, BitVec.add_assoc]

private theorem arg_events (site : Site) (s : Arm64.State) :
    decodedEvents (arguments site) s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp, quiet (s.pc + 8#64) s.sp] := by
  cases site <;> simp (config := {decide := true}) [arguments, Site.offset, quiet,
    decodedEvents, instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem phase_public {base : Word} {s t curr next : Arm64.State} (site : Site)
    (same : SamePublic s t) (pa : Pointers s curr) (pb : Pointers t next)
    (ca : curr.pc = base + BitVec.ofNat 64 (setupOffset site))
    (cb : next.pc = base + BitVec.ofNat 64 (setupOffset site))
    {a b : List InstructionObservation} (traceA : SiteRun base site curr a) (traceB : SiteRun base site next b) :
    a = b := by
  obtain ⟨hA, tA, argsA, leafA, rfl⟩ := traceA.spec
  obtain ⟨hB, tB, argsB, leafB, rfl⟩ := traceB.spec
  have sp : curr.sp = next.sp := by rw [pa.stack, pb.stack, same.stack]
  have pc : curr.pc = next.pc := ca.trans cb.symm
  have args : hA = hB := by rw [observes argsA, observes argsB, arg_events, arg_events, pc, sp]
  have spArgs (q : Arm64.State) :
      (stateArgs site q).sp = q.sp := by
    have sameSP : (entered site q).sp = (stateArgs site q).sp := by
      rw [entered, call, Crypto.Poly1305.ARM64.call_state]
      rfl
    exact sameSP.symm.trans (enter_effect site q).sp
  have called := call_observation_public (s := stateArgs site curr) (t := stateArgs site next)
    (BitVec.ofInt 64 (arm64MulDelta - site.armOffset))
    ((call_pc base site ca).trans (call_pc base site cb).symm)
    ((spArgs curr).trans (sp.trans (spArgs next).symm))
  have entryA := enter_effect site curr
  have entryB := enter_effect site next
  have pointers : PublicRegisters ([0,1,2,30] : List (BitVec 5)) (entered site curr) (entered site next) := by
    have jA := call_link base site ca
    have jB := call_link base site cb
    refine ⟨jA.1.trans jB.1.symm, entryA.sp.trans (sp.trans entryB.sp.symm), ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · change (entered site curr).readReg64 .x0 = (entered site next).readReg64 .x0
      rw [entryA.output, entryB.output, pa.output, pb.output, same.layout]
    · change (entered site curr).readReg64 .x1 = (entered site next).readReg64 .x1
      rw [entryA.left, entryB.left, pa.input, pb.input, same.layout]
    · change (entered site curr).readReg64 .x2 = (entered site next).readReg64 .x2
      rw [entryA.right, entryB.right, pa.scalar, pb.scalar, same.layout]
    · exact jA.2.trans jB.2.symm
  have leaf := Crypto.BlsFpMul.ARM64.public_trace leafA leafB pointers
  simp only [args, leaf, call, called]

theorem body_public {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (one : BodyRun base a.cpu e) (two : BodyRun base b.cpu f) :
    e = f := by
  obtain ⟨hA, aA, bA, startA, firstA, secondA, rfl⟩ := one.spec
  obtain ⟨hB, aB, bB, startB, firstB, secondB, rfl⟩ := two.spec
  obtain ⟨_, _, ⟨dataA⟩, _⟩ := run_body a
  obtain ⟨_, _, ⟨dataB⟩, _⟩ := run_body b
  have initA := captured_facts a
  have initB := captured_facts b
  have entry : hA = hB := by
    rw [observes startA, observes startB, entry_events, entry_events, same.pc, same.stack]
  have first := phase_public .low same initA.pointers initB.pointers
    (by rw [initA.pc, a.pc]; rfl) (by rw [initB.pc, b.pc]; rfl) firstA firstB
  have second := phase_public .high same dataA.low.pointers dataB.low.pointers dataA.low.pc dataB.low.pc secondA secondB
  rw [entry, first, second]

private theorem return_events {base : Word} (c : Invocation base) (b : Body c) :
    decodedEvents (restoreCode 96#64) (afterBody c.cpu) =
      frameReturnEvents (base + 72#64) (c.cpu.sp - 96#64) 96#64 (c.cpu.readReg64 .lr) := by
  let ready := afterBody c.cpu
  have sp : ready.sp = c.cpu.sp - 96#64 := b.high.pointers.stack
  have pc : ready.pc = base + 72#64 := b.high.pc
  have aligned : ready.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [sp, c.saveAligned]
    rfl
  have permits (i : Fin 12) : ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp]
    apply b.high.context.readable
    rw [← frame_eq]
    exact caller_region_read _ _ (save_valid c) (fun p h => c.readStack p (saved_inside c p h)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have link : ready.mem.read64 (ready.sp + 8#64) = c.cpu.readReg64 .lr := by
    rw [sp]
    exact saved_bytes c b 1
  have seen := restore_code_events ready 96#64 aligned permits
  rw [link, sp, pc] at seen
  exact seen

theorem public_trace {base : Word} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List InstructionObservation} (one : CallRun base a.cpu e) (two : CallRun base b.cpu f) :
    e = f := by
  obtain ⟨p, r, bodyA, finishA, rfl⟩ := one.spec
  obtain ⟨q, s, bodyB, finishB, rfl⟩ := two.spec
  obtain ⟨_, _, ⟨dataA⟩, _⟩ := run_body a
  obtain ⟨_, _, ⟨dataB⟩, _⟩ := run_body b
  rw [body_public a b same bodyA bodyB, observes finishA, observes finishB, return_events a dataA,
    return_events b dataB, same.stack, same.link]

end Crypto.BlsFp2MulFp.ARM64
