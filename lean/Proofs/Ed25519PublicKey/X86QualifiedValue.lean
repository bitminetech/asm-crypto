import Proofs.Ed25519PublicKey.ReferenceBridge
import Proofs.Ed25519Expand.X86Equal
import Proofs.Ed25519PointMul.X86Equal
import Proofs.Ed25519PointEncode.X86Ambient

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86
open PointAdd.X86_64 (pointAt)
open PointMul.X86_64 (scalarAt)
open FePow.X86_64 (fieldAt)

theorem expansion_scalar {base : Val} {profile : Expand.X86_64.LinkProfile}
    {call : Expand.X86_64.Invocation base profile} {out}
    (result : Expand.X86_64.NativeResult call out) :
    scalarAt out (call.cpu.regs.get .rsi) = (Crypto.Reference.Ed25519ExpandRFC.reference call.seed).1 := by
  apply Vector.ext
  intro i hi
  simp only [scalarAt, Vector.getElem_ofFn, result.scalar ⟨i, hi⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem nativeValuesAgree {expand mul encode : Val} {profile : Expand.X86_64.LinkProfile}
    (expansion : Expand.X86_64.Invocation expand profile) {expanded}
    (expandedValue : Expand.X86_64.NativeResult expansion expanded)
    (multiply : PointMul.X86_64.Call mul) {multiplied}
    (multipliedValue : PointMul.X86_64.SerialResult multiply multiplied)
    (encoder : PointEncode.X86_64.Call encode) {out}
    (encodedValue : PointEncode.X86_64.ReferenceResult encoder out)
    (scalarLink : scalarAt multiply.cpu (PointMul.X86_64.scalarRegion multiply.cpu).base =
      scalarAt expanded (expansion.cpu.regs.get .rsi))
    (basePoint : pointAt multiply.cpu (PointMul.X86_64.inputRegion multiply.cpu).base = basePointBytes)
    (pointLink : PointEncode.X86_64.pointAt encoder.cpu =
      pointAt multiplied (PointMul.X86_64.outputRegion multiply.cpu).base) :
    fieldAt out (PointEncode.X86_64.outputRegion encoder.cpu).base = rfcPublicKey expansion.seed := by
  have product : PointMul.Result (scalarAt multiply.cpu (PointMul.X86_64.scalarRegion multiply.cpu).base)
      basePointBytes (pointAt multiplied (PointMul.X86_64.outputRegion multiply.cpu).base) basePointBytes_formed := by
    have adjust (p : PointEncode.PointBytes) (h : p = basePointBytes) (valid : PointEncode.WellFormed p)
        (scalar : Vector UInt8 32) (out : PointEncode.PointBytes) (good : PointMul.Result scalar p out valid) :
        PointMul.Result scalar basePointBytes out basePointBytes_formed := by
      cases h
      exact good
    exact adjust _ basePoint _ _ _ multipliedValue.result
  have claim := rfc_child_composition expansion.seed _ _ (scalarLink.trans (expansion_scalar expandedValue)) product
  have bytes := encodedValue.bytes
  change fieldAt out (PointEncode.X86_64.outputRegion encoder.cpu).base =
    (PointEncode.reference (PointEncode.X86_64.pointAt encoder.cpu)).2 at bytes
  rw [pointLink, claim] at bytes
  exact bytes

end Crypto.Ed25519.PublicKey.X86_64.Qualified
