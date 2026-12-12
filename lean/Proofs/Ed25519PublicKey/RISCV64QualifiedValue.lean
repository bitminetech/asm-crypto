import Proofs.Ed25519PublicKey.ReferenceBridge
import Proofs.Ed25519Expand.RISCV64Equal
import Proofs.Ed25519PointMul.RISCV64Ambient
import Proofs.Ed25519PointEncode.RISCV64Ambient

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (Addr)
open PointAdd.RISCV64 (pointAt)
open PointMul.RISCV64 (scalarAt)
open FePow.RISCV64 (fieldAt)

theorem expansion_scalar {base : Addr} {call : Expand.RISCV64.Invocation base} {out}
    (result : Expand.RISCV64.NativeResult call out) :
    scalarAt out (call.cpu.reg 11#5) = (Crypto.Reference.Ed25519ExpandRFC.reference call.seed).1 := by
  apply Vector.ext
  intro i hi
  simp only [scalarAt, Vector.getElem_ofFn, result.scalar ⟨i, hi⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem nativeValuesAgree {expand mul encode : Addr}
    (expansion : Expand.RISCV64.Invocation expand) {expanded}
    (expandedValue : Expand.RISCV64.NativeResult expansion expanded)
    (multiply : PointMul.RISCV64.Call mul) {multiplied}
    (multipliedValue : PointMul.RISCV64.ReferenceResult multiply multiplied)
    (encoder : PointEncode.RISCV64.Call encode) {out}
    (encodedValue : PointEncode.RISCV64.ReferenceResult encoder out)
    (scalarLink : scalarAt multiply.cpu (PointMul.RISCV64.scalarRegion multiply.cpu).base =
      scalarAt expanded (expansion.cpu.reg 11#5))
    (basePoint : pointAt multiply.cpu (PointMul.RISCV64.inputRegion multiply.cpu).base = basePointBytes)
    (pointLink : PointEncode.RISCV64.pointAt encoder.cpu =
      pointAt multiplied (PointMul.RISCV64.outputRegion multiply.cpu).base) :
    fieldAt out (PointEncode.RISCV64.outputRegion encoder.cpu).base = rfcPublicKey expansion.seed := by
  have product : PointMul.Result (scalarAt multiply.cpu (PointMul.RISCV64.scalarRegion multiply.cpu).base)
      basePointBytes (pointAt multiplied (PointMul.RISCV64.outputRegion multiply.cpu).base) basePointBytes_formed := by
    have adjust (p : PointEncode.PointBytes) (h : p = basePointBytes) (valid : PointEncode.WellFormed p)
        (scalar : Vector UInt8 32) (out : PointEncode.PointBytes) (good : PointMul.Result scalar p out valid) :
        PointMul.Result scalar basePointBytes out basePointBytes_formed := by
      cases h
      exact good
    exact adjust _ basePoint _ _ _ multipliedValue.value
  have claim := rfc_child_composition expansion.seed _ _ (scalarLink.trans (expansion_scalar expandedValue)) product
  have bytes := encodedValue.bytes
  rw [pointLink, claim] at bytes
  exact bytes

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
