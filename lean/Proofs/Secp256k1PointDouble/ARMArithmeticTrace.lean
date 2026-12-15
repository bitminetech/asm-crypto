import Proofs.Secp256k1PointDouble.ARMFieldTrace

namespace Crypto.Secp256k1.PointDouble.ARM64

open Arm64 (State)

set_option maxRecDepth 15000
set_option maxHeartbeats 6500000

private theorem same_frame_after {base : BitVec 64} {i : CallIndex} {s t : State} {a b}
    (same : PublicFrame s t) (left : Returned base i s (performed i s) a)
    (right : Returned base i t (performed i t) b) :
    PublicFrame (performed i s) (performed i t) :=
  ⟨left.pc.trans right.pc.symm, left.stack.trans (same.stack.trans right.stack.symm),
    left.output.trans (same.output.trans right.output.symm),
    left.coefficientAddress.trans (same.coefficient.trans right.coefficientAddress.symm),
    left.modulusAddress.trans (same.modulus.trans right.modulusAddress.symm)⟩

/-- Across a pair of linked arithmetic sequences the field coordinates may
    differ, while the observations depend only on public addresses. -/
theorem arithmetic_trace_public {base : BitVec 64} (indices : List CallIndex) {start finish : Nat}
    {s t outS outT : State} {leftEvents rightEvents}
    (control : follows indices start finish = true) (pc : s.pc = base + BitVec.ofNat 64 start)
    (same : PublicFrame s t) (left : Resources base s) (right : Resources base t)
    (runS : CallSequence base indices s leftEvents outS) (runT : CallSequence base indices t rightEvents outT) :
    leftEvents = rightEvents := by
  induction indices generalizing start s t outS outT leftEvents rightEvents with
  | nil =>
    cases runS
    cases runT
    rfl
  | cons i rest ih =>
    have shape : start = argumentOffset i ∧ follows rest (callOffset i + 4) finish = true := by
      simpa [follows] using control
    have site : s.pc = base + BitVec.ofNat 64 (argumentOffset i) := shape.1 ▸ pc
    cases runS with
    | cons _ _ headS effectS tailS =>
      cases runT with
      | cons _ _ headT effectT tailT =>
        have a := field_trace_public same i site left right effectS.status effectT.status
        have b := ih shape.2 effectS.pc (same_frame_after same effectS effectT)
          (resources_after left headS effectS) (resources_after right headT effectT) tailS tailT
        rw [a, b]

end Crypto.Secp256k1.PointDouble.ARM64
