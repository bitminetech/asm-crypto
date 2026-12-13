import Proofs.BlsG2Compress.ARMAfterSign
import Proofs.BlsFp2SignBit.Arithmetic

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length frameMem)

structure BodyResult (base : Address) (origin out : State) : Prop where
  cursor : Cursor base origin out 176
  context : Context base origin out
  platform : Platform origin out
  infinity : out.readReg64 .x21 = BitVec.ofNat 64
    (Crypto.BlsG2Affine.decode (point origin)).isInfinity.toNat
  sign : out.mem.read64 (signArea origin).base = signOf origin
  hi : (readWords out.mem (Coefficient.high.destination origin).base).bytes.toList =
    Coefficient.high.encoding origin
  lo : (readWords out.mem (Coefficient.low.destination origin).base).bytes.toList =
    Coefficient.low.encoding origin
  calleeSave : ∀ p, (savedArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  outside : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p →
    out.mem.cells p = origin.mem.cells p

private theorem captured_words {base : Address} (c : Invocation base) (offset : Nat)
    (room : offset + 48 ≤ 288) :
    readWords (captured c.cpu).mem ((input c.cpu).base + BitVec.ofNat 64 offset) =
      readWords c.cpu.mem ((input c.cpu).base + BitVec.ofNat 64 offset) := by
  apply Crypto.BlsFp2Mul.read_field_agree _
    (regionSlice_valid _ _ _ c.validInput room)
  intro p held
  apply captured_outside c
  intro saved
  exact c.stackInput p ⟨regionSlice_inside _ _ _ c.validInput room p held, saved_inside c p saved⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1800000 in
theorem capture_infinity {base : Address} (c : Invocation base) :
    infinityOf c.cpu = BitVec.ofNat 64 (Crypto.BlsG2Affine.decode (point c.cpu)).isInfinity.toNat := by
  have lo := captured_words c 192 (by decide)
  have hi := captured_words c 240 (by decide)
  unfold infinityOf
  change readWords (captured c.cpu).mem (c.cpu.readReg64 .x0 + 192#64) = _ at lo
  change readWords (captured c.cpu).mem (c.cpu.readReg64 .x0 + 240#64) = _ at hi
  rw [lo, hi, infinity_agrees _ c.canonical]
  apply congrArg (fun flag : Bool => BitVec.ofNat 64 flag.toNat)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, BitVec.or_eq_zero_iff, decide_eq_true_eq]
  have highAddress : (input c.cpu).base + 240#64 = (input c.cpu).base + 192#64 + 48#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [highAddress]
  exact and_congr (Crypto.BlsFp2SignBit.zero_reduce
    (readWords c.cpu.mem ((input c.cpu).base + 192#64)))
    (Crypto.BlsFp2SignBit.zero_reduce
      (readWords c.cpu.mem ((input c.cpu).base + 192#64 + 48#64)))

private theorem sign_outside {base : Address} (c : Invocation base) {s t : State}
    (p : Address) (step : AfterSign base c.cpu s t) (frame : ¬(frame c.cpu).Contains p) :
    t.mem.cells p = s.mem.cells p :=
  step.unchanged p (fun h => frame (sign_work_inside c p h)) (fun h => frame (sign_value_inside c p h))

private theorem sign_keeps_bytes {base : Address} (c : Invocation base) {s t : State}
    (step : AfterSign base c.cpu s t) (i : Coefficient) :
    readWords t.mem (i.destination c.cpu).base = readWords s.mem (i.destination c.cpu).base := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (i.destination_valid c)
  intro p held
  exact sign_outside c p step (fun h => c.stackOutput p ⟨i.destination_inside c p held, h⟩)

private theorem body_result {base : Address} (c : Invocation base) {s t : State} {events}
    (before : ThroughBytes base c.cpu s) (sign : AfterSign base c.cpu s t)
    (path : LinkedExecution (imageAt base) s events t) : BodyResult base c.cpu t := by
  have context := before.context.advance path
    (fun p held => sign_outside c p sign (fun h => c.stackInput p ⟨held, h⟩))
    (fun p held => sign_outside c p sign (fun h => c.noConstantWrite p (.inr h) held))
  refine ⟨sign.cursor, context, before.platform.trans sign.platform,
    (sign.infinity.trans before.infinity).trans (capture_infinity c), sign.sign, ?_, ?_, ?_, ?_⟩
  · rw [sign_keeps_bytes c sign .high]
    exact before.high
  · rw [sign_keeps_bytes c sign .low]
    exact before.low
  · intro p held
    have work : (signWork c.cpu).Disjoint (savedArea c.cpu) :=
      regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide : 1120+432 ≤ 1760) (by decide : 1760+96 ≤ 1856)
    have slot : (signArea c.cpu).Disjoint (savedArea c.cpu) :=
      regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide : 1744+8 ≤ 1760) (by decide : 1760+96 ≤ 1856)
    exact (sign.unchanged p (fun h => work p ⟨h,held⟩) (fun h => slot p ⟨h,held⟩)).trans
      (before.saved p held)
  · intro p awayStack awayOut
    exact (sign_outside c p sign awayStack).trans (before.outside p awayStack awayOut)

set_option maxRecDepth 23000 in
set_option maxHeartbeats 9500000 in
theorem body_pair {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ 2164 + Crypto.BlsG2Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      BodyResult base a.cpu outA ∧ BodyResult base b.cpu outB := by
  obtain ⟨s, t, front, beforeBound, pathA, pathB, readyA, readyB⟩ := through_bytes a b same
  obtain ⟨outA, outB, signs, signBound, runA, runB, resultA, resultB⟩ := sign_pair a b readyA readyB same
  have shared := invoke_public .signBit (readyA.cursor.pc.trans readyB.cursor.pc.symm)
    (by rw [readyA.cursor.stack, readyB.cursor.stack, same.stack])
  have matching := pathB.append runB
  rw [← shared] at matching
  refine ⟨outA, outB, _, ?_, pathA.append runA, matching,
    body_result a readyA resultA runA, body_result b readyB resultB runB⟩
  simp only [List.length_append, invokeEvents, List.length_singleton, decodedEvents_length,
    Crypto.BlsFp2SignBit.ARM64.StandardCall.stepBound] at *
  have setup : Callee.signBit.arguments.length = 2 := rfl
  rw [setup]
  omega

end Crypto.BlsG2Compress.ARM64
