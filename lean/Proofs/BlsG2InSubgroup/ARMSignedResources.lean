import Proofs.BlsG2InSubgroup.ARMGrants

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsG2MulNegX.ARM64 (Input Output sourceAt source destination point pos neg)
variable {base : Word} {c : Invocation base} {s : State} {a b d : Slot}
  {q : EthLib.Cryptography.Bls.G2}

theorem pool_source {v : Word} {i : Input} (h : i ≠ .point) :
    source v s i = sourceAt v 0 i := by
  cases i <;> first | contradiction | rfl

def signedResources (h : Nested c s .signed) (x : point s = loc c.cpu a)
    (y : pos s = loc c.cpu b) (z : neg s = loc c.cpu d)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (bp : b ≠ .input) (dp : d ≠ .input)
    (na : a ≠ .result) (nb : b ≠ .result) (nd : d ≠ .result)
    (src : Holds s.mem (loc c.cpu a) q) :
    BlsG2MulNegX.ARM64.Resources (target base .signed) := by
  have input : source (target base .signed) s .point = slot c.cpu a := congrArg pointRegion x
  have plus : destination s .pos = slot c.cpu b := congrArg pointRegion y
  have minus : destination s .neg = slot c.cpu d := congrArg pointRegion z
  have grant (i : Output) (p : Word) (hit : (destination s i).Contains p) :
      (scopeAt base c.cpu).exclusive p := by
    cases i with
    | stack => exact .inl (h.inside p hit)
    | pos => exact .inl (c.inStack b bp p (plus ▸ hit))
    | neg => exact .inl (c.inStack d dp p (minus ▸ hit))
  have immutable (i : Output) : (destination s i).Disjoint (slot c.cpu a) := by
    cases i with
    | stack => exact h.safe a (fun _ => na)
    | pos => rw [plus];exact c.layout.apart b a ab.symm
    | neg => rw [minus];exact c.layout.apart d a ad.symm
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    aligned := h.aligned
    alignedBase := h.base_aligned
    alignedReturn := h.link
    code := fun i => h.code (.signed i)
    codeValid := fun i => c.codeValid (.signed i)
    sourceValid := by
      intro i
      by_cases hi : i = .point
      · rw [hi,input];exact c.layout.valid a
      · rw [pool_source hi];exact h.tables.signed.valid i hi
    destValid := by
      intro i
      cases i with
      | stack => exact h.valid
      | pos => rw [plus];exact c.layout.valid b
      | neg => rw [minus];exact c.layout.valid d
    disjoint := by
      intro i j ne
      cases i <;> cases j <;> try contradiction
      · rw [plus];exact h.safe b (fun _ => nb)
      · rw [minus];exact h.safe d (fun _ => nd)
      · rw [plus];exact fun p u => h.safe b (fun _ => nb) p u.symm
      · rw [plus,minus];exact c.layout.apart b d bd
      · rw [minus];exact fun p u => h.safe d (fun _ => nd) p u.symm
      · rw [minus,plus];exact c.layout.apart d b bd.symm
    immutable := by
      intro i j
      by_cases hj : j = .point
      · rw [hj,input];exact immutable i
      · rw [pool_source hj]
        exact fun p u => c.separate p (grant i p u.1) (.inr (.inl (.inl ⟨j,hj,u.2⟩)))
    separate := fun i j p u => c.separate p (grant i p u.1) (.inl ⟨.signed j,u.2⟩)
    reads := by
      intro i
      by_cases hi : i = .point
      · rw [hi,input];exact h.readSlot a
      · rw [pool_source hi];exact fun p hit => h.readPool p (.inl ⟨i,hi,hit⟩)
    readDest := by
      intro i
      cases i with
      | stack => exact h.readStack
      | pos => rw [plus];exact h.readSlot b
      | neg => rw [minus];exact h.readSlot d
    writes := fun i p hit => h.writable p (grant i p hit)
    alignedSource := by rw [x];exact c.layout.aligned a
    alignedPos := by rw [y];exact c.layout.aligned b
    alignedNeg := by rw [z];exact c.layout.aligned d
    canonical := by rw [x];exact src.canonical
    parameterMatches := h.tables.signed.parameterMatches
    modulusMatches := h.tables.signed.modulusMatches
    inverseMatches := h.tables.signed.inverseMatches
    squaredMatches := h.tables.signed.squaredMatches
    squareModuli := h.tables.signed.squareModuli
    squareInverse := h.tables.signed.squareInverse
    oneMatches := h.tables.signed.oneMatches
    negModulus := h.tables.signed.negModulus
  }

#print axioms signedResources
end Crypto.BlsG2InSubgroup.ARM64
