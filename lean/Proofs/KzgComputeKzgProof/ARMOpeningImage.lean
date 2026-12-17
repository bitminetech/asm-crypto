import Proofs.KzgComputeKzgProof.ARMOpeningMap

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-- Static code, pool contents and linked child placement. -/
structure PointImage (rom : Region → Prop) (c : Context) (extra : Address → Prop) : Prop where
  tables : BatchInverse.ARM64.Inversion.Constants c.frame c.inv c.entry
  apart : Inversion.Separate c.req c.inv
  aligned : c.base.toNat % 4 = 0
  code : (wrapper c.base).CodeLoaded c.entry.mem
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  subtraction : Fixed c (subRegion c)
  countRead : ∀ p, (Region.mk c.count 8).Contains p → c.entry.mem.canRead p 1 = true
  childCode : (BatchInverse.ARM64.wrapper c.child).CodeLoaded c.entry.mem
  subCode : (FrSub.ARM64.program c.sub).CodeLoaded c.entry.mem
  mulCode : Frozen c.req (FrMul.ARM64.programRegion c.mul)
  image : ImageFacts c
  placed : Placed rom c

end Crypto.Kzg.ProofImpl.ARM64

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.ARM64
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

end Crypto.Kzg.ComputeKzgProof.ARM64
