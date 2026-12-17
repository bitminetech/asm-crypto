import Proofs.KzgComputeKzgProof.ARMOpeningImage
import Proofs.KzgComputeBlobKzgProof.ARMOpeningMap

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Arm64 (State)

variable {rom : Region → Prop} {base : Word} {s u v : State} {size : Nat} {c : Invocation rom base s size}

def OpeningLoaded (c : Invocation rom base s size) : Prop :=
  ∀ u, SameImage rom base s u → OpeningArgs base s u size →
    Crypto.Kzg.ProofImpl.ARM64.PointImage rom (openingContext c u) (openingROM c u)

variable (h : AtCall c u) (a : OpeningArgs base s u size)

include h a in
theorem opening_apart (p : Address) :
    (openingScope c u).exclusive p → ¬(openingScope c u).shared p := by
  intro own shared
  rcases shared with data | ext
  · have l := opening_layout h a
    exact own.elim (l.apart p (.inl data)) (l.valid.fixed p data)
  · exact ext.2 own

include h a in
theorem opening_ready (l : Crypto.Kzg.ProofImpl.ARM64.PointImage rom (openingContext c u) (openingROM c u)) :
    Crypto.Kzg.ProofImpl.ARM64.Ready (openingContext c u) (openingContext c u).entry := by
  have route := opening_route h a
  refine {
    layout := opening_layout (u := u) h a
    tables := l.tables
    apart := l.apart
    aligned := l.aligned
    code := l.code
    read := ?_
    write := ?_
    size := l.size
    countValue := l.countValue
    subtraction := l.subtraction
    countRead := l.countRead
    childCode := l.childCode
    subCode := l.subCode
  }
  · intro p hit
    have held : (openingScope c u).protected p := by
      rcases hit with (data | work) | stk
      · exact .inl (.inl data)
      · exact .inr (.inr work)
      · exact .inr (.inl stk)
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_read held (h.read p (route.protects p held))
  · intro p hit
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_write hit (h.write p (route.exclusive p hit))

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
