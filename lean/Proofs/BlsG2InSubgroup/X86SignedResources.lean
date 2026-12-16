import Proofs.BlsG2InSubgroup.X86Grants

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

open Crypto.BlsG2MulNegX.X86_64 (Input Output source destination point pos neg)
variable {a b d : Slot} {q : EthLib.Cryptography.Bls.G2}

theorem signed_included (h : Nested c s .signed) (x : point s = loc c.cpu a)
    (y : pos s = loc c.cpu b) (z : neg s = loc c.cpu d)
    (bp : b ≠ .input) (dp : d ≠ .input) :
    Included (BlsG2MulNegX.X86_64.scopeAt (target base .signed) s) (scopeAt base c.cpu) := by
  have input : source (target base .signed) s .point = slot c.cpu a := congrArg pointRegion x
  have plus : destination s .pos = slot c.cpu b := congrArg pointRegion y
  have minus : destination s .neg = slot c.cpu d := congrArg pointRegion z
  have grant (i : Output) (p : Val) (hit : (destination s i).Contains p) :
      (scopeAt base c.cpu).exclusive p := by
    cases i with
    | stack => exact .inl (h.inside p hit)
    | pos => exact c.workGrant bp (plus ▸ hit)
    | neg => exact c.workGrant dp (minus ▸ hit)

  have write (p : Val) (e : (BlsG2MulNegX.X86_64.scopeAt (target base .signed) s).exclusive p) :
      (scopeAt base c.cpu).exclusive p := e.elim (fun i hit => grant i p hit)
  refine ⟨?_,write⟩
  rintro p ((code|⟨i,u⟩)|e)
  · exact .inl (h.shared p (.inl code))
  · by_cases a' : i = .point
    · rw [a',input] at u;exact c.held a p u
    · by_cases li : i = .link
      · subst i;exact .inr (.inl (h.linkInside p u))
      · exact .inl (h.shared p (.inr ⟨i,a',li,u⟩))
  · exact .inr (write p e)

def signedResources (h : Nested c s .signed) (x : point s = loc c.cpu a)
    (y : pos s = loc c.cpu b) (z : neg s = loc c.cpu d)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (bp : b ≠ .input) (dp : d ≠ .input)
    (src : Holds (byteView s.mem) (loc c.cpu a) q) :
    BlsG2MulNegX.X86_64.Resources (target base .signed) := by
  have input : source (target base .signed) s .point = slot c.cpu a := congrArg pointRegion x
  have plus : destination s .pos = slot c.cpu b := congrArg pointRegion y
  have minus : destination s .neg = slot c.cpu d := congrArg pointRegion z
  have grant (i : Output) (p : Val) (hit : (destination s i).Contains p) :
      (scopeAt base c.cpu).exclusive p := by
    cases i with
    | stack => exact .inl (h.inside p hit)
    | pos => exact c.workGrant bp (plus ▸ hit)
    | neg => exact c.workGrant dp (minus ▸ hit)
  have immutable (i : Output) : (destination s i).Disjoint (slot c.cpu a) := by
    cases i with
    | stack => exact h.apart a
    | pos => rw [plus];exact c.layout.apart b a ab.symm
    | neg => rw [minus];exact c.layout.apart d a ad.symm
  have tab : BlsG2MulNegX.X86_64.CofactorTables (target base .signed) s c.authority := h.tables
  exact {
    cpu := s
    live := h.live
    authority := c.authority
    pc := h.pc
    alignedStack := h.aligned
    returnCanonical := h.canonicalLink
    sourceValid := by
      intro i
      by_cases hi : i = .point
      · rw [hi,input];exact c.layout.valid a
      · by_cases li : i = .link
        · subst i;exact h.linkValid
        · exact tab.constantsValid i hi li
    destValid := by
      intro i
      cases i with
      | stack => exact h.valid
      | pos => rw [plus];exact c.layout.valid b
      | neg => rw [minus];exact c.layout.valid d
    disjoint := by
      intro i j ne
      cases i <;> cases j <;> try contradiction
      · rw [plus];exact h.apart b
      · rw [minus];exact h.apart d
      · rw [plus];exact fun p u => h.apart b p u.symm
      · rw [plus,minus];exact c.layout.apart b d bd
      · rw [minus];exact fun p u => h.apart d p u.symm
      · rw [minus,plus];exact c.layout.apart d b bd.symm
    immutable := by
      intro i j
      by_cases hj : j = .point
      · rw [hj,input];exact immutable i
      · by_cases lj : j = .link
        · subst j
          cases i with
          | stack => exact h.linkStack
          | pos => rw [plus];exact h.slotLink b
          | neg => rw [minus];exact h.slotLink d
        · exact fun p u => c.separate p (grant i p u.1) (h.shared p (.inr ⟨j,hj,lj,u.2⟩))
    separate := fun i j p u => c.separate p (grant i p u.1) (h.shared p (.inl ⟨j,u.2⟩))
    reads := by
      intro i
      by_cases hi : i = .point
      · rw [hi,input];exact c.reads a
      · by_cases li : i = .link
        · subst i;exact h.readLink
        · exact tab.poolRead i hi li
    readDest := by
      intro i
      cases i with
      | stack => exact h.readStack
      | pos => rw [plus];exact c.reads b
      | neg => rw [minus];exact c.reads d
    writes := fun i p hit => c.writes p (grant i p hit)
    alignedSource := by rw [x];exact c.layout.aligned a
    alignedPos := by rw [y];exact c.layout.aligned b
    alignedNeg := by rw [z];exact c.layout.aligned d
    canonicalInput := by rw [x];exact src.canonical
    code := tab.code
    codeExtent := tab.codeExtent
    executeCode := tab.executeCode
    alignedParameter := tab.alignedParameter
    parameterMatches := tab.parameterMatches
    negModulus := tab.negModulus
    mulTarget := tab.mulTarget
    negTarget := tab.negTarget
    mulReturn := tab.mulReturn
    negReturn := tab.negReturn
    doubleCanonical := tab.doubleCanonical
    addCanonical := tab.addCanonical
    afterDouble := tab.afterDouble
    afterAdd := tab.afterAdd
    afterFinal := tab.afterFinal
    addCallee := tab.addCallee
    addDoubleReturn := tab.addDoubleReturn
    addResume := tab.addResume
    doubleCallee := tab.doubleCallee
    doubleResume := tab.doubleResume
    arithmeticModulus := tab.arithmeticModulus
    modulusMatches := tab.modulusMatches
    inverseMatches := tab.inverseMatches
    oneMatches := tab.oneMatches
  }

#print axioms signedResources
end Crypto.BlsG2InSubgroup.X86_64
