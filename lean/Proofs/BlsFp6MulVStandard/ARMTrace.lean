import Proofs.BlsFp6MulVStandard.ARMPath
import Proofs.BlsFp2MulNrStandard.ARMTrace
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp6MulVStandard.ARM64

open Crypto.X25519.Add (Word)
open Crypto.BlsFp6MulV.ARM64 (Phase copy)
open Crypto.BlsFp6MulV (copyRotation middleFromHigh lowToMiddle)
open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move pairSource pairTarget)
open Crypto.Poly1305.ARM64 (Replay run_append addImm subImm callerEnter callerLeave reserveLocals reserve_locals
  releaseLocals release_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events restore_code_events
  frameEnterEvents frameReturnEvents enter_code enteredState frameMem restoreCode writeWords_canRead writeWords_canWrite)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] afterHigh afterMiddle afterCopy childEntry arguments

private theorem observes {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay image s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

private def quiet (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private def entrySetup : List Arm64.Instr := [move .x19 .x1, move .x20 .x0,
  addImm .x0 .x20 192, addImm .x1 .sp 0]

private theorem setup_events (s : Arm64.State) :
    decodedEvents entrySetup s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp,
      quiet (s.pc + 8#64) s.sp, quiet (s.pc + 12#64) s.sp] := by
  simp (config := {decide := true}) [entrySetup, quiet, decodedEvents, instructionObservation, dataAccesses,
    move, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    BitVec.add_assoc]

private theorem reserve_event (s : Arm64.State) :
    instructionObservation (subImm .sp .sp 96) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 96#64, []⟩ := by
  change InstructionObservation.mk s.pc
    (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 96) s).pc s.sp
    (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 96) s).sp (dataAccesses (subImm .sp .sp 96) s) = _
  rw [reserve_locals]
  rfl

private theorem release_event (s : Arm64.State) :
    instructionObservation (addImm .sp .sp 96) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 96#64, []⟩ := by
  change InstructionObservation.mk s.pc
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 96) s).pc s.sp
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 96) s).sp (dataAccesses (addImm .sp .sp 96) s) = _
  rw [release_locals]
  rfl

private theorem entry_events (s : Arm64.State) (align : s.spAligned = true)
    (frameAlign : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents prepare s = frameEnterEvents s.pc s.sp 96#64 ++
      [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, temporary s, []⟩,
       quiet (s.pc+32#64) (temporary s), quiet (s.pc+36#64) (temporary s),
       quiet (s.pc+40#64) (temporary s), quiet (s.pc+44#64) (temporary s)] := by
  change decodedEvents (callerEnter 96 ++ entrySetup) s = _
  rw [callerEnter, List.append_assoc, decodedEvents_append, save_code_events _ _ align frameAlign writes,
    enter_code _ _ align frameAlign writes]
  change _ ++ (instructionObservation (subImm .sp .sp 96) (enteredState s 96#64) ::
    decodedEvents entrySetup (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 96) (enteredState s 96#64))) = _
  rw [reserve_event, reserve_locals, setup_events]
  simp [enteredState, reserveLocals, temporary, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub]

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  source : input s = input t
  target : output s = output t
  link : s.readReg64 .lr = t.readReg64 .lr

private theorem frame_public (s : Arm64.State) (b : Boundary s) :
    (s.sp - 96#64) &&& 15#64 = 0#64 := by
  have h := alignment_add s.sp (-96#64) (beq_iff_eq.mp b.stackAligned) (by decide)
  simpa only [BitVec.sub_eq_add_neg] using h

private theorem writes_frame (s : Arm64.State) (b : Boundary s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * (i : Fin 12).val)) 8 = true := by
  rw [← frame_base]
  exact window_w b.writeStack 144 _ (by have := i.isLt; change 144 + 8 * (i : Fin 12).val + 8 ≤ 240; omega)

private theorem return_events (s : Arm64.State) (b : Boundary s) (t : Arm64.State) (c : ChildState s t) (r : Rotation s t) :
    decodedEvents (callerLeave 96) (afterCopy t) =
      [⟨s.pc + 220#64, s.pc + 224#64, temporary s, s.sp - 96#64, []⟩] ++
      frameReturnEvents (s.pc + 224#64) (s.sp - 96#64) 96#64 (s.readReg64 .lr) := by
  let ready := releaseLocals (afterCopy t) 96
  have sp : ready.sp = s.sp - 96#64 := by
    change (afterCopy t).sp + 96#64 = _
    rw [r.stack, temporary]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -192#64 + 96#64 = -96#64 by decide]
  have pc : ready.pc = s.pc + 224#64 := by change (afterCopy t).pc + 4#64 = _; rw [r.cursor, BitVec.add_assoc]; rfl
  have align : ready.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [sp]
    exact beq_iff_eq.mpr (frame_public s b)
  have readable (i : Fin 12) : ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8 * (i : Fin 12).val)) 8 = true := by
    have mem : ready.mem = (afterCopy t).mem := rfl
    rw [sp, mem, r.memory]
    unfold copyRotation lowToMiddle middleFromHigh Crypto.BlsFp12Conjugate.copyWords
    apply writeWords_canRead
    apply writeWords_canRead
    apply writeWords_canRead
    apply c.readable
    rw [← frame_base]
    exact window_r b.readStack 144 _ (by have := i.isLt; change 144 + 8 * (i : Fin 12).val + 8 ≤ 240; omega)
  have link : ready.mem.read64 (ready.sp + 8#64) = s.readReg64 .lr := by
    rw [sp]
    exact saved_word s b t c r 1
  change (instructionObservation (addImm .sp .sp 96) (afterCopy t) ::
    decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 96) (afterCopy t))) = _
  rw [release_event, release_locals, restore_code_events _ _ align readable, link, sp, pc, r.cursor, r.stack]
  simp only [List.singleton_append, temporary, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    show -192#64 + 96#64 = -96#64 by decide]
  rfl

private def copyTrace (s : Arm64.State) : List InstructionObservation :=
  let temp := temporary s
  let src := input s
  let dst := output s
  let pc := s.pc
  [quiet (pc+52#64) temp, quiet (pc+56#64) temp] ++
    Crypto.BlsG1Neg.ARM64.pairEventsSeries 6 (pc+60#64) temp (src+96#64) (dst+192#64) ++
  [quiet (pc+108#64) temp, quiet (pc+112#64) temp] ++
    Crypto.BlsG1Neg.ARM64.pairEventsSeries 6 (pc+116#64) temp src (dst+96#64) ++
  [quiet (pc+164#64) temp, quiet (pc+168#64) temp] ++
    Crypto.BlsG1Neg.ARM64.pairEventsSeries 6 (pc+172#64) temp temp dst ++
  [⟨pc+220#64, pc+224#64, temp, s.sp-96#64, []⟩] ++
    frameReturnEvents (pc+224#64) (s.sp-96#64) 96#64 (s.readReg64 .lr)

private theorem finish_events (s : Arm64.State) (b : Boundary s) (t : Arm64.State) (c : ChildState s t) (r : Rotation s t) :
    decodedEvents suffix t = copyTrace s := by
  change decodedEvents ((Phase.high.setup ++ copy) ++ ((Phase.middle.setup ++ copy) ++
    ((Phase.low.setup ++ copy) ++ callerLeave 96))) t = _
  rw [decodedEvents_append, r.high.observed]
  have h : runDecoded (Phase.high.setup ++ copy) t = afterHigh t := by rw [afterHigh]; rfl
  rw [h, decodedEvents_append, r.middle.observed]
  have m : runDecoded (Phase.middle.setup ++ copy) (afterHigh t) = afterMiddle t := by rw [afterMiddle]; rfl
  rw [m, decodedEvents_append, r.low.observed]
  have l : runDecoded (Phase.low.setup ++ copy) (afterMiddle t) = afterCopy t := by rw [afterCopy]; rfl
  rw [l, return_events s b t c r]
  simp only [Phase.events, Phase.source, Phase.target, r.middle.stack, r.high.stack, c.sp,
    r.middle.savedSrc, r.high.savedSrc, c.src, r.middle.savedDst, r.high.savedDst, c.dst,
    r.middle.pc, r.high.pc, c.returns, BitVec.add_assoc, List.append_assoc, copyTrace, quiet]
  rfl

private theorem child_paired {a b : Word}
    {ca : Crypto.BlsFp2MulNrStandard.ARM64.Call a} {cb : Crypto.BlsFp2MulNrStandard.ARM64.Call b}
    (base : a = b) (left : Crypto.BlsFp2MulNrStandard.ARM64.Routes ca)
    (right : Crypto.BlsFp2MulNrStandard.ARM64.Routes cb)
    (pub : PublicRegisters Crypto.BlsFp2MulNrStandard.ARM64.publicEntry ca.cpu cb.cpu) :
    left.observations = right.observations := by
  subst b
  exact Crypto.BlsFp2MulNrStandard.ARM64.paired_trace left right pub

theorem public_trace {s t : Arm64.State} {is : Invocation s} {it : Invocation t} (same : SamePublic s t)
    {headS tailS headT tailT childS childT}
    (first : Serial s is headS tailS childS) (second : Serial t it headT tailT childT) :
    headS ++ [instructionObservation branch (arguments s)] ++ childS.observations ++ tailS =
      headT ++ [instructionObservation branch (arguments t)] ++ childT.observations ++ tailT := by
  have bs := is.boundary
  have bt := it.boundary
  have ps := prepared_boundary s bs
  have pt := prepared_boundary t bt
  have es := placed_child s ps
  have et := placed_child t pt
  have temp : temporary s = temporary t := congrArg (· - 192#64) same.stack
  have start : headS = headT := by
    rw [observes first.before, observes second.before, entry_events s bs.stackAligned (frame_public s bs) (writes_frame s bs),
      entry_events t bt.stackAligned (frame_public t bt) (writes_frame t bt), same.pc, same.stack, temp]
  have jump : instructionObservation branch (arguments s) = instructionObservation branch (arguments t) :=
    call_observation_public _ (by rw [ps.cursor, pt.cursor, same.pc]) (by rw [ps.sp, pt.sp, temp])
  have address : PublicRegisters Crypto.BlsFp2MulNrStandard.ARM64.publicEntry (childEntry s) (childEntry t) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [es.1, et.1, same.pc]
    · rw [es.2.2.2.1, et.2.2.2.1, temp]
    · intro r hr
      simp only [Crypto.BlsFp2MulNrStandard.ARM64.publicEntry, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with eq | eq | eq <;> subst r
      · change input (childEntry s) = input (childEntry t)
        rw [es.2.2.2.2.1, et.2.2.2.2.1, same.source]
      · change output (childEntry s) = output (childEntry t)
        rw [es.2.2.2.2.2.1, et.2.2.2.2.2.1, temp]
      · change (childEntry s).readReg64 .lr = (childEntry t).readReg64 .lr
        rw [es.2.1, et.2.1, same.pc]
  have nested : childS.observations = childT.observations := child_paired (congrArg (· + BitVec.ofInt 64 Image.arm64CalleeDelta) same.pc) childS childT address
  have finish : tailS = tailT := by
    rw [observes first.after, observes second.after, finish_events s bs _ first.childState first.rotated,
      finish_events t bt _ second.childState second.rotated]
    unfold copyTrace
    rw [same.pc, same.source, same.target, temp, same.stack, same.link]
  rw [start, jump, nested, finish]

end Crypto.BlsFp6MulVStandard.ARM64
