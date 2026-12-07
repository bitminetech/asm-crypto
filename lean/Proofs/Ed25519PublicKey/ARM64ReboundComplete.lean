import Proofs.Ed25519PublicKey.ARM64ReboundArithmetic

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey (reference)
open Crypto.Baseline (Authority BorrowScope)

set_option maxRecDepth 8192 in
private theorem reboundPointRounds {base : Word} {s t a b : Arm64.State} {seedS seedT : Vector UInt8 32}
    (left : PreparedArithmetic base s a seedS) (right : PreparedArithmetic base t b seedT)
    (pointS : PointStart base s a seedS) (pointT : PointStart base t b seedT) (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay (rootMultiplyEntry a) es (mulReturned (rootMultiplyEntry a)) ∧
      LinkedReplay (rootMultiplyEntry b) es (mulReturned (rootMultiplyEntry b)) ∧
      es.length ≤ 256 * 262960 + 256 := by
  have pointSP := pointS.stack.trans ((congrArg (· - 288#64) sp).trans pointT.stack.symm)
  have destination := pointS.output.trans ((congrArg (· - 288#64 + 64#64) sp).trans pointT.output.symm)
  have scalar := pointS.scalarAddress.trans ((congrArg (· - 288#64) sp).trans pointT.scalarAddress.symm)
  exact pointMul_linkedTracePublic_count left.multiply right.multiply
    pointSP destination scalar (pointS.basePoint.trans pointT.basePoint.symm) (pointS.returnPC.trans pointT.returnPC.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem reboundEncodeStages {base : Word} {s t a b : Arm64.State} {seedS seedT : Vector UInt8 32}
    (left : PreparedArithmetic base s a seedS) (right : PreparedArithmetic base t b seedT)
    (sp : s.sp = t.sp) (out : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ es, LinkedReplay (mulReturned (rootMultiplyEntry a)) es (reboundEncoded base a) ∧
      LinkedReplay (mulReturned (rootMultiplyEntry b)) es (reboundEncoded base b) ∧
      es.length ≤ 3 + (255 * 8256 + 16896) := by
  have mulSP := left.mulSP.trans ((congrArg (· - 288#64) sp).trans right.mulSP.symm)
  obtain ⟨handoff, jumpS, jumpT, countJump⟩ := reboundEncodeHandoff_matched left.mulPC right.mulPC
    mulSP left.mulLive right.mulLive left.mulCode right.mulCode
  have encSP := left.encSP.trans ((congrArg (· - 288#64) sp).trans right.encSP.symm)
  have encDst := left.encDst.trans (out.trans right.encDst.symm)
  have encSrc := left.encSource.trans ((congrArg (· - 224#64) sp).trans right.encSource.symm)
  obtain ⟨encode, middleS, middleT, countEncode⟩ := encoder_linkedTracePublic_count left.encode right.encode
    encSP encDst encSrc (left.encLink.trans right.encLink.symm)
  exact ⟨_, jumpS.append middleS, jumpT.append middleT, by simp only [List.length_append]; omega⟩

private theorem preserveEncodedField {s t : Arm64.State} (address : Word) (mem : s.mem = t.mem) :
    fieldAt s address = fieldAt t address :=
  congrArg (fun m : Arm64.Memory => (Crypto.X25519.Add.ARM64.readWords m address).bytes) mem

attribute [local irreducible] reboundEncoded mulReturned rootMultiplyEntry reboundRootReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem reboundArithmetic_matched {base : Word} {s t a b : Arm64.State} {seedS seedT : Vector UInt8 32}
    (left : PreparedArithmetic base s a seedS) (right : PreparedArithmetic base t b seedT)
    (pointS : PointStart base s a seedS) (pointT : PointStart base t b seedT)
    (rootS : RootOpenMemory base s) (rootT : RootOpenMemory base t)
    (sp : s.sp = t.sp) (out : s.readReg64 .x1 = t.readReg64 .x1) (ra : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay (rootMultiplyEntry a) es (reboundRootReturned (reboundEncoded base a)) ∧
      LinkedReplay (rootMultiplyEntry b) es (reboundRootReturned (reboundEncoded base b)) ∧
      PublicKeyABI s (reboundRootReturned (reboundEncoded base a)) ∧
      PublicKeyABI t (reboundRootReturned (reboundEncoded base b)) ∧
      fieldAt (reboundRootReturned (reboundEncoded base a)) (s.readReg64 .x1) = reference seedS ∧
      fieldAt (reboundRootReturned (reboundEncoded base b)) (t.readReg64 .x1) = reference seedT ∧
      es.length ≤ 256 * 262960 + 256 + 3 + (255 * 8256 + 16896) + 16 := by
  obtain ⟨mul, firstS, firstT, countMul⟩ := reboundPointRounds left right pointS pointT sp
  obtain ⟨encode, middleS, middleT, countEncode⟩ := reboundEncodeStages left right sp out
  obtain ⟨tail, lastS, lastT, abiS, abiT, memS, memT, countTail⟩ :=
    reboundEpilogue_matched rootS rootT left.encodedCode right.encodedCode left.encodedPC right.encodedPC
      left.encodedLive right.encodedLive left.restored right.restored sp ra
  have outputS := (preserveEncodedField (s.readReg64 .x1) memS).trans left.publicKey
  have outputT := (preserveEncodedField (t.readReg64 .x1) memT).trans right.publicKey
  exact ⟨_, (firstS.append middleS).append lastS, (firstT.append middleT).append lastT,
    abiS, abiT, outputS, outputT, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem reboundPublicKey_matched {windows : Bool} {base : Word} {s t : Arm64.State}
    {seedS seedT : Vector UInt8 32} {scopeS scopeT : BorrowScope} {authS authT : Authority}
    (left : RootArithmeticMemory windows base scopeS s) (right : RootArithmeticMemory windows base scopeT t)
    (expS : PhysicalExpandCall windows (base + 832#64) s.sp (rootExpandEntry s) seedS authS)
    (expT : PhysicalExpandCall windows (base + 832#64) s.sp (rootExpandEntry t) seedT authT)
    (sp : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (output : s.readReg64 .x1 = t.readReg64 .x1) (ra : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es a b, LinkedReplay s es a ∧ LinkedReplay t es b ∧
      PublicKeyABI s a ∧ PublicKeyABI t b ∧ fieldAt a (s.readReg64 .x1) = reference seedS ∧
      fieldAt b (t.readReg64 .x1) = reference seedT ∧ es.length ≤ 70000000 := by
  obtain ⟨front, expandedS, expandedT, rootS, rootT, pointS, pointT, keepS, keepT, headCount⟩ :=
    root_throughPointCallUniform left.root right.root expS expT sp input
  have preparedS := reboundPrepareArithmetic left pointS keepS
  have preparedT := reboundPrepareArithmetic right pointT keepT
  obtain ⟨last, stepS, stepT, abiS, abiT, outS, outT, tailCount⟩ :=
    reboundArithmetic_matched preparedS preparedT pointS pointT left.root right.root sp output ra
  exact ⟨_, _, _, rootS.append stepS, rootT.append stepT, abiS, abiT, outS, outT, by
    simp only [List.length_append]
    omega⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
