import Proofs.BlsFp2Sqrt.ARMDeltaLinked
import Proofs.BlsFp2Sqrt.ARMZeroLoop
import Proofs.BlsFp2Sqrt.ARMValues
import Proofs.BlsFp2Sqrt.ARMCompareStage

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFp2Mul (fieldRegion fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

def zeroHead : List Instr := [addImm .x13 .x20 48, setZero .x15, initializeCounter]
def deltaHead : List Instr :=
  [compareZero .x15, move .x13 .x20, addImm .x14 .sp 48, initializeCounter]
def zerosStart (s : State) : State := runDecoded zeroHead s
def zeroDone (s : State) : State := runDecoded (scanZero 6) (zerosStart s)
def deltaStart (s : State) : State := runDecoded deltaHead (zeroDone s)
def deltaDone (s : State) : State := deltaLoop (deltaStart s) 6

theorem delta_heads :
    checkStraightLine wrapperImage 204 zeroHead = true ∧
    checkStraightLine wrapperImage 232 deltaHead = true := by decide +kernel

structure ZeroSetup (s t : State) : Prop where
  read : t.readReg64 .x13 = s.readReg64 .x20 + 48#64
  zero : t.readReg64 .x15 = 0#64
  counter : t.readReg64 .x16 = 6#64
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + 12#64

private theorem zero_head_state (s : State) : ZeroSetup s (zerosStart s) := by
  constructor <;> simp (config := {decide := true}) [zerosStart, zeroHead, setZero, initializeCounter,
    runDecoded, addImm, execInstWithSvc, execAddSubImm, evalAddSub, execMoveWide,
    addWithCarry64_add, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.setPC, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]

structure DeltaSetup (s t : State) : Prop where
  read : t.readReg64 .x13 = s.readReg64 .x20
  write : t.readReg64 .x14 = s.sp + 48#64
  zero : t.pstate.z = (s.readReg64 .x15 == 0#64)
  counter : t.readReg64 .x16 = 6#64
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + 16#64

private theorem delta_head_state (s : State) :
    DeltaSetup s (runDecoded deltaHead s) := by
  have zero (x : BitVec 64) : (AddWithCarry64 x (~~~0#64) true).2.z = (x == 0#64) := by
    change ((AddWithCarry64 x (~~~0#64) true).1 == 0#64) = _
    rw [addWithCarry64_sub, BitVec.sub_zero]
  constructor <;> simp (config := {decide := true}) [deltaHead, compareZero, move, initializeCounter,
    runDecoded, addImm, execInstWithSvc, execAddSubImm, evalAddSub, execMoveWide, execLogicalShift,
    evalLogical, shiftVal, shift64, addWithCarry64_add, checkRegSPAligned,
    State.setPState, State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPC,
    State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]
  exact zero _

private def workRegisters (r : Nat) := r == 19 || r == 20 || r == 21 || r == 22 || r == 23

private theorem zero_frame (s : State) : RegisterFrame workRegisters s (zeroDone s) := by
  unfold zeroDone zerosStart
  rw [← Crypto.Poly1305.ARM64.run_append]
  apply decoded_register_frame
  decide +kernel

private theorem delta_frame (n : Nat) (s : State) : RegisterFrame workRegisters s (deltaLoop s n) := by
  induction n with
  | zero => exact RegisterFrame.refl _ _
  | succ n ih =>
    apply ih.trans
    apply decoded_register_frame
    decide +kernel

private theorem delta_full_frame (s : State) : RegisterFrame workRegisters s (deltaDone s) := by
  apply (zero_frame s).trans
  apply RegisterFrame.trans (b := deltaStart s)
  · apply decoded_register_frame
    decide +kernel
  · exact delta_frame 6 _

structure DeltaComputed {base : Address} (c : Invocation base) (s : State) : Prop where
  next : Cursor base c.cpu (deltaDone s) 272
  value : workValue c.cpu (deltaDone s) 1 =
    (if (inputFp c.cpu 1).isZero then fromFp (inputFp c.cpu 0) else workValue c.cpu s 1)
  unchanged : ∀ p, ¬(slot c.cpu 1).Contains p → (deltaDone s).mem.cells p = s.mem.cells p
  norm : (deltaDone s).readReg64 .x21 = s.readReg64 .x21

structure DeltaPrepared {base : Address} (c : Invocation base) (s : State) : Prop where
  setup : DeltaRights (deltaStart s)
  live : (deltaStart s).status = .Running
  pc : (deltaStart s).pc = base + 248#64
  sp : (deltaStart s).sp = s.sp
  sourcePtr : (deltaStart s).readReg64 .x13 = (inputArea c.cpu).base
  targetPtr : (deltaStart s).readReg64 .x14 = (slot c.cpu 1).base
  counter : (deltaStart s).readReg64 .x16 = 6#64
  zero : (deltaStart s).pstate.z = (inputFp c.cpu 1).isZero
  memory : (deltaStart s).mem = s.mem

abbrev PrefixEvents (s : State) :=
  decodedEvents zeroHead s ++
    zeroLoopEvents ((zerosStart s).pc) ((zerosStart s).sp) 6 ((zerosStart s).readReg64 .x13) ++
    decodedEvents deltaHead (zeroDone s)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem delta_prepare {base : Address} (c : Invocation base) {s : State}
    (before : Cursor base c.cpu s 204) :
    LinkedExecution (imageAt base) s (PrefixEvents s) (deltaStart s) ∧ DeltaPrepared c s := by
  let u := zerosStart s
  let v := zeroDone s
  have z := zero_head_state s
  obtain ⟨entry, e⟩ := fragment_replay delta_heads.1 before.pc (before.context.loaded .wrapper)
    (z.live.trans before.live)
  have first : LinkedExecution (imageAt base) s entry u :=
    replay_linked (routine := Image.wrapper) e (checkStraightLine_permitted delta_heads.1)
  have readAt : u.readReg64 .x13 = (coefficient c.cpu 1).base := by rw [z.read, before.pointers.input]; rfl
  have rights := (operand_readable c before.context (.input 1)).read
  have read : readableWords u.mem 6 (u.readReg64 .x13) := by
    rw [z.mem, readAt]
    exact read_words_six _ _ rights
  have uPC : u.pc = base + 216#64 := by rw [z.pc, before.pc, BitVec.add_assoc]; rfl
  have checked := zero_loop 6 u uPC (first.keeps_code (before.context.loaded .wrapper))
    (z.live.trans before.live) (by decide) z.counter read
  have vPC : v.pc = base + 232#64 := by
    change (runDecoded (scanZero 6) u).pc = _
    rw [checked.pc, uPC]
    rw [if_neg (by decide : (6 : Nat) ≠ 0), BitVec.add_assoc]
    rfl
  have h : DeltaSetup v (deltaStart s) := delta_head_state v
  have awake : (deltaStart s).status = .Running := h.live.trans (checked.live.trans (z.live.trans before.live))
  obtain ⟨finish, f⟩ := fragment_replay delta_heads.2 vPC
    (checked.path.keeps_code (first.keeps_code (before.context.loaded .wrapper))) awake
  have third : LinkedExecution (imageAt base) v finish (deltaStart s) :=
    replay_linked (routine := Image.wrapper) f (checkStraightLine_permitted delta_heads.2)
  have path := (first.append checked.path).append third
  have memory : (deltaStart s).mem = s.mem := h.mem.trans (checked.memory.trans z.mem)
  have stack : v.sp = s.sp := checked.sp.trans z.stack
  have src : (deltaStart s).readReg64 .x13 = (inputArea c.cpu).base :=
    h.read.trans (((zero_frame s).regs 20#5 (by decide)).trans before.pointers.input)
  have dst : (deltaStart s).readReg64 .x14 = (slot c.cpu 1).base := by
    rw [h.write, stack]
    exact before.pointers.address (.work 1)
  have loc : (deltaStart s).pc = base + 248#64 := by rw [h.pc, vPC, BitVec.add_assoc]; rfl
  have zeroArea : coefficient c.cpu 0 = fieldRegion (inputArea c.cpu).base := by
    change (⟨(inputArea c.cpu).base + 0#64, 48⟩ : Region) = _
    rw [BitVec.add_zero]
    rfl
  have validInput : (fieldRegion (inputArea c.cpu).base).Valid :=
    zeroArea ▸ operand_valid c (.input 0)
  have notAlias : (fieldRegion (slot c.cpu 1).base).Disjoint (fieldRegion (inputArea c.cpu).base) :=
    zeroArea ▸ work_input_disjoint c 1 0
  have goods : DeltaRights (deltaStart s) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [src]; exact validInput
    · rw [dst]; exact slot_valid c 1
    · rw [src, dst]; exact notAlias
    · intro i
      rw [src, memory]
      have q := (operand_readable c before.context (.input 0)).read i
      change s.mem.canRead (((inputArea c.cpu).base + 0#64) + BitVec.ofNat 64 (i.val * 8)) 8 = true at q
      simpa only [BitVec.add_zero, Nat.mul_comm] using q
    · intro i
      rw [dst, memory]
      simpa only [Nat.mul_comm] using (operand_readable c before.context (.work 1)).read i
    · intro i
      rw [dst, memory]
      simpa only [Nat.mul_comm] using slot_writes c before.context 1 i
  have compare : v.readReg64 .x15 = 0#64 ↔ fieldValue s.mem (coefficient c.cpu 1).base = 0 := by
    change (runDecoded (scanZero 6) u).readReg64 .x15 = _ ↔ _
    rw [checked.cmp, z.zero, z.mem, readAt]
    exact zero_fold _ _
  have norm := operand_eq c before.context 1
  change fieldValue s.mem (coefficient c.cpu 1).base = _ at norm
  have flag : (deltaStart s).pstate.z = (inputFp c.cpu 1).isZero := by
    rw [h.zero]
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => (zero_value _).mp (norm ▸ compare.mp (beq_iff_eq.mp h)),
      fun h => beq_iff_eq.mpr (compare.mpr (norm.symm ▸ (zero_value _).mpr h))⟩
  refine ⟨?_, ⟨goods, awake, loc, h.stack.trans stack, src, dst, h.counter, flag, memory⟩⟩
  rw [e.decoded_events, f.decoded_events] at path
  exact path

theorem delta_stage {base : Address} (c : Invocation base) {s : State}
    (before : Cursor base c.cpu s 204) :
    ∃ events, LinkedExecution (imageAt base) s events (deltaDone s) ∧ DeltaComputed c s ∧
      events = PrefixEvents s ++ deltaSchedule (base + 248#64) s.sp
        (inputArea c.cpu).base (slot c.cpu 1).base 6 := by
  obtain ⟨front, prep⟩ := delta_prepare c before
  have tail := delta_linked (deltaStart s) prep.setup prep.pc
    (front.keeps_code (before.context.loaded .wrapper)) prep.live prep.counter 6 (by decide)
  rw [prep.pc, prep.sp, prep.sourcePtr, prep.targetPtr] at tail
  have march := delta_loop_effect (deltaStart s) 6 (by decide) prep.counter prep.setup
  have total : LinkedExecution (imageAt base) s _ (deltaDone s) := front.append tail
  have mem : (deltaDone s).mem = deltaMem (deltaStart s) 6 := march.memory
  have kept (p : Address) (outside : ¬(slot c.cpu 1).Contains p) : (deltaDone s).mem.cells p = s.mem.cells p := by
    rw [mem, deltaMem, prep.targetPtr, prep.memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 _ (caller_outside_delta _ (slot_valid c 1) _ outside)
  have rights := before.context.advance total
    (fun p h => kept p (fun hit => c.constantsDisjoint p (.inr (slot_inside c 1 p hit)) h))
    (fun p h => kept p (fun hit => c.stackInput p ⟨slot_inside c 1 p hit, h⟩))
    (fun p h => kept p (fun hit => slot_saved_disjoint c 1 p ⟨hit, h⟩))
    (fun p h => kept p (fun hit => h (slot_inside c 1 p hit)))
  have regs := delta_full_frame s
  have pointers : Pointers base c.cpu (deltaDone s) := by
    refine ⟨(regs.regs 20#5 (by decide)).trans before.pointers.input,
      (regs.regs 19#5 (by decide)).trans before.pointers.output,
      (regs.regs 23#5 (by decide)).trans before.pointers.exponent, ?_⟩
    exact march.sp.trans (prep.sp.trans before.pointers.work)
  have pc : (deltaDone s).pc = base + 272#64 := by
    change (deltaLoop (deltaStart s) 6).pc = _
    rw [march.pc, if_pos (by decide : (6 : Nat) = 6), prep.pc, BitVec.add_assoc]
    rfl
  have value : workValue c.cpu (deltaDone s) 1 =
      (if (inputFp c.cpu 1).isZero then fromFp (inputFp c.cpu 0) else workValue c.cpu s 1) := by
    have ref := congrArg Crypto.BlsFpNeg.Words.value (delta_value (deltaStart s))
    rw [prep.targetPtr, prep.sourcePtr, prep.zero, prep.memory] at ref
    change (readWords (deltaDone s).mem (slot c.cpu 1).base).value = _
    rw [mem, ref]
    split
    · have eq := operand_eq c before.context (0 : Fin 2)
      change (readWords s.mem ((inputArea c.cpu).base + 0#64)).value = _ at eq
      simpa only [BitVec.add_zero] using eq
    · rfl
  exact ⟨_, total, ⟨⟨pointers, rights, pc, march.live.trans prep.live⟩, value, kept,
    regs.regs 21#5 (by decide)⟩, rfl⟩

private theorem neutral_prefix (s t : State) (samePC : s.pc = t.pc) (sameStack : s.sp = t.sp) :
    decodedEvents zeroHead s = decodedEvents zeroHead t := by
  simp (config := {decide := true}) [zeroHead, setZero, initializeCounter, decodedEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execAddSubImm, evalAddSub, execMoveWide,
    addImm, State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    State.setPC, RegFile.read, RegFile.write, samePC, sameStack, BitVec.add_assoc]

private theorem delta_head_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents deltaHead s = decodedEvents deltaHead t := by
  simp (config := {decide := true}) [deltaHead, setZero, initializeCounter, decodedEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execAddSubImm, evalAddSub, execMoveWide,
    execLogicalShift, evalLogical, move, compareZero, addImm, addWithCarry64_add, checkRegSPAligned,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
    State.setPC, RegFile.read, RegFile.write, pc, sp, BitVec.add_assoc]

theorem delta_pair {base : Address} (c d : Invocation base) {s t : State}
    (left : Cursor base c.cpu s 204) (right : Cursor base d.cpu t 204)
    (layout : SameLayout c.cpu d.cpu) :
    ∃ events, events.length ≤ 72 ∧ LinkedExecution (imageAt base) s events (deltaDone s) ∧
      LinkedExecution (imageAt base) t events (deltaDone t) ∧ DeltaComputed c s ∧ DeltaComputed d t := by
  obtain ⟨sEvents, sWalk, effectsS, eventS⟩ := delta_stage c left
  obtain ⟨tEvents, tWalk, effectsT, eventT⟩ := delta_stage d right
  obtain ⟨_, preS⟩ := delta_prepare c left
  obtain ⟨_, preT⟩ := delta_prepare d right
  have initial := left.pc.trans right.pc.symm
  have initialSP : s.sp = t.sp := by rw [left.pointers.work, right.pointers.work, work_base, work_base, layout.stack]
  have zS := zero_head_state s
  have zT := zero_head_state t
  have setupS : DeltaSetup (zeroDone s) (deltaStart s) := delta_head_state (zeroDone s)
  have setupT : DeltaSetup (zeroDone t) (deltaStart t) := delta_head_state (zeroDone t)
  have afterPC : (zeroDone s).pc = (zeroDone t).pc := by
    have h := preS.pc.trans preT.pc.symm
    rw [setupS.pc, setupT.pc, BitVec.add_left_inj] at h
    exact h
  have afterSP : (zeroDone s).sp = (zeroDone t).sp := by
    rw [← setupS.stack, ← setupT.stack, preS.sp, preT.sp, initialSP]
  have samePrefix : PrefixEvents s = PrefixEvents t := by
    unfold PrefixEvents
    rw [neutral_prefix s t initial initialSP, zS.pc, zT.pc, zS.stack, zT.stack,
      zS.read, zT.read, left.pointers.input, right.pointers.input, layout.input, initial, initialSP,
      delta_head_public (zeroDone s) (zeroDone t) afterPC afterSP]
  have sameTarget := same_arg layout base (.work 1)
  change (slot c.cpu 1).base = (slot d.cpu 1).base at sameTarget
  have equals : sEvents = tEvents := by rw [eventS, eventT, samePrefix, initialSP, layout.input, sameTarget]
  have countZero (pc sp p : Address) : (zeroLoopEvents pc sp 6 p).length = 24 := rfl
  have countDelta (pc sp p q : Address) : (deltaSchedule pc sp p q 6).length = 36 := rfl
  have count : sEvents.length ≤ 72 := by
    rw [eventS]
    unfold PrefixEvents
    simp only [List.length_append, countZero, countDelta, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    decide +kernel
  exact ⟨_, count, sWalk, equals.symm ▸ tWalk, effectsS, effectsT⟩

end Crypto.BlsFp2Sqrt.ARM64
