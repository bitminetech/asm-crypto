import Proofs.Ed25519PublicKey.ARM64QualifiedTransitions
import Proofs.Ed25519PublicKey.ReferenceBridge

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open PointMul.ARM64 (inputScalar inputPoint outputPoint scalarAt)
open PointAdd.ARM64 (pointAt)

attribute [local irreducible] Crypto.Reference.Ed25519ExpandRFC.reference basePointBytes rfcPublicKey

theorem scalarOfExpand {profile base s expanded entered}
    (call : Expand.ARM64.Invocation (expandBase base) profile)
    (started : ExpandEntryABI base s call.cpu) (result : Expand.ARM64.NativeResult call expanded)
    (args : MulArguments base expanded entered)
    (preserved : ∀ i : Fin 32, entered.mem.read8 (expanded.sp + BitVec.ofNat 64 i.val) =
      expanded.mem.read8 (expanded.sp + BitVec.ofNat 64 i.val)) :
    scalarAt entered (inputScalar entered).base = (Crypto.Reference.Ed25519ExpandRFC.reference call.seed).1 := by
  have stack : expanded.sp = call.cpu.readReg64 .x1 := result.abi.stack.trans (started.sp.trans started.expanded.symm)
  apply Vector.ext
  intro i hi
  simp only [scalarAt, Vector.getElem_ofFn, inputScalar]
  rw [args.scalar, preserved ⟨i, hi⟩, stack, result.scalar ⟨i, hi⟩]

theorem mulUsesBasePoint {base s entered} (args : MulArguments base s entered)
    (literal : ∀ i : Fin 128, entered.mem.read8 (base + 6160#64 + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec) :
    pointAt entered (inputPoint entered).base = basePointBytes := by
  apply Vector.ext
  intro i hi
  simp only [PointAdd.ARM64.pointAt, Vector.getElem_ofFn, inputPoint]
  rw [args.point, literal ⟨i, hi⟩]

theorem mulFeedsEncode {base before middle out entered} (mulArgs : MulArguments base before middle)
    (returned : out.sp = middle.sp) (args : EncodeArguments base out entered)
    (preserved : ∀ i : Fin 128, entered.mem.read8 (out.sp + 64#64 + BitVec.ofNat 64 i.val) =
      out.mem.read8 (out.sp + 64#64 + BitVec.ofNat 64 i.val)) :
    PointEncode.ARM64.pointAt entered = pointAt out (outputPoint middle).base := by
  apply Vector.ext
  intro i hi
  simp only [PointEncode.ARM64.pointAt, PointAdd.ARM64.pointAt, Vector.getElem_ofFn,
    PointEncode.ARM64.inputRegion, outputPoint]
  rw [args.point, preserved ⟨i, hi⟩, mulArgs.result, returned, mulArgs.stack]

theorem nativeValuesAgree {profile base s expanded middle multiplied entered encoded}
    (expand : Expand.ARM64.Invocation (expandBase base) profile)
    (started : ExpandEntryABI base s expand.cpu)
    (expandedOK : Expand.ARM64.NativeResult expand expanded)
    (mul : PointMul.ARM64.Invocation (mulBase base))
    (mulStart : mul.cpu = middle) (mulArgs : MulArguments base expanded middle)
    (mulOK : PointMul.ARM64.ActualResult mul multiplied)
    (encode : PointEncode.ARM64.Invocation (encodeBase base))
    (encodeStart : encode.cpu = entered) (encodeArgs : EncodeArguments base multiplied entered)
    (encodeOK : PointEncode.ARM64.ReferenceResult encode encoded)
    (literal : ∀ i : Fin 128, middle.mem.read8 (base + 6160#64 + BitVec.ofNat 64 i.val) =
      basePointBytes[i.val].toBitVec)
    (scalarKept : ∀ i : Fin 32, middle.mem.read8 (expanded.sp + BitVec.ofNat 64 i.val) =
      expanded.mem.read8 (expanded.sp + BitVec.ofNat 64 i.val))
    (pointKept : ∀ i : Fin 128, entered.mem.read8 (multiplied.sp + 64#64 + BitVec.ofNat 64 i.val) =
      multiplied.mem.read8 (multiplied.sp + 64#64 + BitVec.ofNat 64 i.val)) :
    FePow.ARM64.fieldAt encoded (PointEncode.ARM64.outputRegion encode.cpu).base =
      rfcPublicKey expand.seed := by
  have scalarBytes : scalarAt mul.cpu (inputScalar mul.cpu).base =
      (Crypto.Reference.Ed25519ExpandRFC.reference expand.seed).1 := by
    rw [mulStart]
    exact scalarOfExpand expand started expandedOK mulArgs scalarKept
  have pointBytes : pointAt mul.cpu (inputPoint mul.cpu).base = basePointBytes := by
    rw [mulStart]
    exact mulUsesBasePoint mulArgs literal
  have outputBytes : PointEncode.ARM64.pointAt encode.cpu = pointAt multiplied (outputPoint mul.cpu).base := by
    rw [encodeStart, mulStart]
    exact mulFeedsEncode mulArgs (mulOK.abi.stack.trans (congrArg State.sp mulStart)) encodeArgs pointKept
  have value := mulOK.value
  have transport {scalar : Vector UInt8 32} {point bytes : PointEncode.PointBytes}
      {ok : PointEncode.WellFormed point}
      (value : PointMul.Result scalar point bytes ok)
      (sc : scalar = (Crypto.Reference.Ed25519ExpandRFC.reference expand.seed).1)
      (pt : point = basePointBytes) :
      PointMul.Result (Crypto.Reference.Ed25519ExpandRFC.reference expand.seed).1 basePointBytes
        bytes basePointBytes_formed := by
    cases sc
    cases pt
    exact value
  have reference : PointMul.Result (Crypto.Reference.Ed25519ExpandRFC.reference expand.seed).1 basePointBytes
      (PointEncode.ARM64.pointAt encode.cpu) basePointBytes_formed := by
    rw [outputBytes]
    exact transport value scalarBytes pointBytes
  exact encodeOK.encoding.trans (congrArg Prod.snd (rfc_child_composition expand.seed _ _ rfl reference))

end Crypto.Ed25519.PublicKey.ARM64.Qualified
