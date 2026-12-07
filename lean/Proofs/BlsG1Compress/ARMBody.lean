import Proofs.BlsG1Compress.ARMPrefix
import Proofs.BlsG1Compress.ARMSignBit

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem)

structure BodyResult (base : Address) (origin out : State) : Prop where
  cursor : Cursor base origin out 128
  context : Context base origin out
  platform : Platform origin out
  infinity : out.readReg64 .x21 = BitVec.ofNat 64 (Crypto.BlsG1Affine.decode (point origin)).isInfinity.toNat
  sign : out.mem.read64 (signArea origin).base = BitVec.ofNat 64
    (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point origin)).toAffine.2).toNat
  encoding : (readWords out.mem (output origin).base).bytes.toList =
    (fieldBytes (Crypto.BlsG1Affine.decode (point origin)).toAffine.1).toList
  calleeSave : ∀ p, (savedArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  outside : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → out.mem.cells p = origin.mem.cells p

private theorem table_stack_inside {base : Address} (c : Invocation base) (p : Address)
    (held : (regionSlice (frame c.cpu) 960 320).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 960+320 ≤ 1488; decide) p held

private theorem sign_inside {base : Address} (c : Invocation base) (p : Address)
    (held : (signArea c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1376+8 ≤ 1488; decide) p held

private theorem bytesContext {base : Address} (c : Invocation base) {s t : State} {events}
    (ctx : Context base c.cpu s) (path : LinkedExecution (imageAt base) s events t)
    (bytes : AfterBytes base c.cpu s t) : Context base c.cpu t :=
  ctx.advance path
    (fun p held => bytes.unchanged p (fun h => c.stackInput p ⟨held, table_stack_inside c p h⟩)
      (fun h => c.apart p ⟨held, h⟩))
    (fun p held => bytes.unchanged p (fun h => c.noConstantWrite p (.inr (table_stack_inside c p h)) held)
      (fun h => c.noConstantWrite p (.inl h) held))

private theorem signContext {base : Address} (c : Invocation base) {s t : State} {events}
    (ctx : Context base c.cpu s) (path : LinkedExecution (imageAt base) s events t)
    (sign : AfterSign base c.cpu s t) : Context base c.cpu t :=
  ctx.advance path
    (fun p held => sign.unchanged p (fun h => c.stackInput p ⟨held, table_stack_inside c p h⟩)
      (fun h => c.stackInput p ⟨held, sign_inside c p h⟩))
    (fun p held => sign.unchanged p (fun h => c.noConstantWrite p (.inr (table_stack_inside c p h)) held)
      (fun h => c.noConstantWrite p (.inr (sign_inside c p h)) held))

theorem capture_infinity {base : Address} (c : Invocation base) :
    ((readWords (captured c.cpu).mem (c.cpu.readReg64 .x0 + 96#64)).value == 0) =
      (Crypto.BlsG1Affine.decode (point c.cpu)).isInfinity := by
  let z := regionSlice (input c.cpu) 96 48
  have region : z = ⟨c.cpu.readReg64 .x0 + 96#64, 48⟩ := rfl
  have same : readWords (captured c.cpu).mem z.base = readWords c.cpu.mem z.base := by
    apply Crypto.BlsFp2Mul.read_field_agree
    · change z.Valid
      exact regionSlice_valid _ _ _ c.validInput (by change 96+48 ≤ 144; decide)
    · intro p held
      apply captured_outside c
      intro hit
      exact c.stackInput p ⟨regionSlice_inside _ _ _ c.validInput (by change 96+48 ≤ 144; decide) p held, saved_inside c p hit⟩
  rw [region] at same
  simp only at same
  rw [same, infinity_agrees _ c.canonical]
  change ((readWords c.cpu.mem (c.cpu.readReg64 .x0 + 96#64)).value == 0) =
    decide (EthLib.Base.ByteOrder.ofLE (readWords c.cpu.mem (c.cpu.readReg64 .x0 + 96#64)).bytes = 0)
  rw [Crypto.BlsFpNeg.ofLE_words]
  exact Bool.eq_iff_iff.mpr (by simp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
private theorem body_result {base : Address} (c : Invocation base) {s t u : State} {events₁ events₂}
    (prefixFacts : PrefixResult base c.cpu s) (first : LinkedExecution (imageAt base) s events₁ t)
    (second : LinkedExecution (imageAt base) t events₂ u)
    (bytes : AfterBytes base c.cpu s t) (sign : AfterSign base c.cpu t u) : BodyResult base c.cpu u := by
  have infinity := sign.infinity.trans (bytes.infinity.trans prefixFacts.infinity)
  rw [capture_infinity c] at infinity
  have result : (readWords u.mem (output c.cpu).base).bytes.toList =
      (fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1).toList := by
    have eq : readWords u.mem (output c.cpu).base = readWords t.mem (output c.cpu).base := by
      apply Crypto.BlsFp2Mul.read_field_agree _ c.validOutput
      intro p held
      exact sign.unchanged p (fun h => c.stackOutput p ⟨held, table_stack_inside c p h⟩)
        (fun h => c.stackOutput p ⟨held, sign_inside c p h⟩)
    rw [eq]
    exact bytes.encoding
  have wider := bytesContext c prefixFacts.context first bytes
  refine ⟨sign.cursor, signContext c wider second sign, (prefixFacts.platform.trans bytes.platform).trans sign.platform,
    infinity, sign.sign, result, ?_, ?_⟩
  · intro p held
    have apartFrame := regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 960+320 ≤ 1392) (by change 1392+96 ≤ 1488; decide)
    have apartSlot := regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 1376+8 ≤ 1392) (by change 1392+96 ≤ 1488; decide)
    have awayFrame : ¬(regionSlice (frame c.cpu) 960 320).Contains p := fun h => apartFrame p ⟨h, held⟩
    have awaySlot : ¬(signArea c.cpu).Contains p := fun h => apartSlot p ⟨h, held⟩
    have awayOut : ¬(output c.cpu).Contains p := fun h => c.stackOutput p ⟨h, saved_inside c p held⟩
    exact (sign.unchanged p awayFrame awaySlot).trans ((bytes.unchanged p awayFrame awayOut).trans (prefixFacts.calleeSave p held))
  · intro p awayFrame awayOut
    have noSub : ¬(regionSlice (frame c.cpu) 960 320).Contains p := fun h => awayFrame (table_stack_inside c p h)
    have noSign : ¬(signArea c.cpu).Contains p := fun h => awayFrame (sign_inside c p h)
    exact (sign.unchanged p noSub noSign).trans ((bytes.unchanged p noSub awayOut).trans (prefixFacts.outside p awayFrame))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem body_pair {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB observed, observed.length ≤ 1049 + Crypto.BlsG1Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu observed outA ∧ LinkedExecution (imageAt base) b.cpu observed outB ∧
      BodyResult base a.cpu outA ∧ BodyResult base b.cpu outB := by
  obtain ⟨s, t, first, firstBound, prefixA, prefixB, dataA, dataB⟩ := prefix_pair a b same
  obtain ⟨u, v, middle, middleBound, bytesA, bytesB, factsA, factsB⟩ :=
    bytes_pair a b dataA.affine dataB.affine dataA.context dataB.context same
  have contextA := bytesContext a dataA.context bytesA factsA
  have contextB := bytesContext b dataB.context bytesB factsB
  obtain ⟨outA, outB, last, lastBound, signA, signB, endA, endB⟩ :=
    sign_pair a b dataA.affine dataB.affine factsA factsB contextA contextB same
  have equalMiddle : invokeEvents .toBytes s = invokeEvents .toBytes t :=
    invoke_public .toBytes (dataA.affine.cursor.pc.trans dataB.affine.cursor.pc.symm)
      (by rw [dataA.affine.cursor.stack, dataB.affine.cursor.stack, same.stack])
  have equalLast : invokeEvents .signBit u = invokeEvents .signBit v :=
    invoke_public .signBit (factsA.cursor.pc.trans factsB.cursor.pc.symm)
      (by rw [factsA.cursor.stack, factsB.cursor.stack, same.stack])
  refine ⟨outA, outB, first ++ ((invokeEvents .toBytes s ++ middle) ++ (invokeEvents .signBit u ++ last)),
    ?_, prefixA.append (bytesA.append signA), ?_, body_result a dataA bytesA signA factsA endA,
    body_result b dataB bytesB signB factsB endB⟩
  · simp only [List.length_append, invokeEvents, decodedEvents_length, List.length_singleton]
    have bytesSetup : Callee.toBytes.arguments.length = 2 := by decide +kernel
    have signSetup : Callee.signBit.arguments.length = 2 := by decide +kernel
    rw [bytesSetup, signSetup]
    omega
  · rw [equalMiddle, equalLast]
    exact prefixB.append (bytesB.append signB)

end Crypto.BlsG1Compress.ARM64
