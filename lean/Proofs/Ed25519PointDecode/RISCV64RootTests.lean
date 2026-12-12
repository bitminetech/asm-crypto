import Proofs.Ed25519PointDecode.RISCV64PrefixContext
import Proofs.Ed25519PointDecode.RISCV64PublicParts

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (execute dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode observePolyCode_length)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

def testValue (y : Encoding) : Encoding :=
  let c := candidateCalls y
  freeze (mul (mul c.root c.root) c.v)

def positiveValue (y : Encoding) : Encoding := freeze (candidateCalls y).u
def negativeValue (y : Encoding) : Encoding := freeze (sub PointDecode.zero (freeze (candidateCalls y).u))

theorem CandidateValues.memo {s out : CPU} {y : Encoding} (candidate : CandidateValues s y)
    (mem : out.mem = s.mem) (sp : out.reg 2#5 = s.reg 2#5) : CandidateValues out y := by
  have h (n : Nat) : fieldAt out (localField out n).base = fieldAt s (localField s n).base := by
    simp only [localField, sp, fieldAt_memory mem]
  exact ⟨(h _).trans candidate.y, (h _).trans candidate.zero, (h _).trans candidate.one,
    (h _).trans candidate.root, (h _).trans candidate.v, (h _).trans candidate.u,
    (h _).trans candidate.test, (h _).trans candidate.positive, (h _).trans candidate.negative⟩

theorem CandidateValues.firstCondition {s : CPU} {y : Encoding} (candidate : CandidateValues s y) :
    sameWords s 224 128 ↔ ofLE (testValue y) = ofLE (positiveValue y) := by
  rw [sameWords_iff]
  change ofLE (fieldAt s (localField s 224).base) =
    ofLE (fieldAt s (localField s 128).base) ↔ _
  rw [candidate.test, candidate.positive]
  rfl

theorem CandidateValues.secondCondition {s : CPU} {y : Encoding} (candidate : CandidateValues s y) :
    sameWords s 224 192 ↔ ofLE (testValue y) = ofLE (negativeValue y) := by
  rw [sameWords_iff]
  change ofLE (fieldAt s (localField s 224).base) =
    ofLE (fieldAt s (localField s 192).base) ↔ _
  rw [candidate.test, candidate.negative]
  rfl

def selectedRoot (y : Encoding) : Option (Bool × Encoding) :=
  if ofLE (testValue y) = ofLE (positiveValue y) then
    some (false, (candidateCalls y).root)
  else if ofLE (testValue y) = ofLE (negativeValue y) then
    some (true, mul (candidateCalls y).root (fieldOperations.sqrtMinusOne))
  else none

theorem selectedRoot_reference (y : Encoding) :
    (selectedRoot y).map (fun selected => freeze selected.2) = checkRoot (candidateCalls y) := by
  unfold selectedRoot checkRoot testValue positiveValue negativeValue
  generalize candidateCalls y = c
  dsimp only
  by_cases first : ofLE (freeze (mul (mul c.root c.root) c.v)) = ofLE (freeze c.u)
  · rw [if_pos first, if_pos first]
    rfl
  · rw [if_neg first, if_neg first]
    by_cases second : ofLE (freeze (mul (mul c.root c.root) c.v)) = ofLE (freeze (sub PointDecode.zero (freeze c.u)))
    · rw [if_pos second, if_pos second]
      rfl
    · rw [if_neg second, if_neg second]
      rfl

theorem evenSite {base offset : Addr} {s : CPU} (a : base.toNat % 2 = 0)
    (b : offset.toNat % 2 = 0) (pc : s.pc = base + offset) : s.pc.toNat % 2 = 0 := by
  rw [pc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

def rootTestParts (y : Encoding) : List Part :=
  [.control .selectDirect, .control .first] ++
    if ofLE (testValue y) = ofLE (positiveValue y) then [] else [.control .second]

set_option maxRecDepth 16000 in
theorem rootTestsSail {base : Addr} {root : BorrowScope} {s original : CPU} {y : Encoding}
    (code : CallerText linkedText base 590 s) (aligned : base.toNat % 2 = 0)
    (pc : s.pc = base + 292#64) (rights : ScopedPermissions root s.mem)
    (candidate : CandidateValues s y)
    (firstData : let selected := execute (selectRoot 32) s
      ∀ a ∈ dataEvents firstCheck selected, a.permitted selected.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (secondData : let compared := execute firstCheck (execute (selectRoot 32) s)
      ∀ a ∈ dataEvents secondCheck compared, a.permitted compared.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (frame : s.reg 2#5 = localStack original) :
    ∃ out events, BorrowedSailTrace root.protected s events out ∧ events.length ≤ 64 ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 18#5 = s.reg 2#5 + 32#64 ∧
      out.pc = base + (match selectedRoot y with
        | none => 556#64
        | some (false, _) => 412#64
        | some (true, _) => 392#64) ∧
      PublicTrace base original (rootTestParts y) events := by
  let selected := execute (selectRoot 32) s
  let first := execute firstCheck selected
  let second := execute secondCheck first
  have selection : BorrowedSailTrace root.protected s (observePolyCode (selectRoot 32) s) selected :=
    selectRootSail false code pc (evenSite aligned (by decide) pc) rights
  obtain ⟨site, memory, stack, selOutput, selSign, selSource⟩ := selectRoot_effect s 32#64
  change selected.pc = _ at site
  have firstSite : selected.pc = base + 296#64 := by rw [site, pc, BitVec.add_assoc]; rfl
  have firstPath := firstCheckSail (code.native selection) firstSite
    (evenSite aligned (by decide) firstSite) (rights.preserved selection.permissions) firstData
  have observed := (PublicTrace.single
    (PublicPart.localControl .selectDirect (by decide) (by decide) pc frame)).append (PublicTrace.single
    (PublicPart.localControl .first (by decide) (by decide) firstSite (stack.trans frame)))
  have afterSelection : CandidateValues selected y := candidate.memo memory stack
  obtain ⟨firstEdge, firstMem, firstSP⟩ := firstCheck_effect selected
  change first.pc = selected.pc + (if sameWords selected 224 128 then 116#64 else 48#64) at firstEdge
  have keptFirst (r : BitVec 5) (live : r ≠ 0#5) (r5 : r ≠ 5#5) (r6 : r ≠ 6#5) (r7 : r ≠ 7#5) :
      first.reg r = selected.reg r := (rootChecks_preserve selected r live r5 r6 r7).1
  have firstOutput := (keptFirst 8#5 (by decide) (by decide) (by decide) (by decide)).trans selOutput
  have firstSign := (keptFirst 9#5 (by decide) (by decide) (by decide) (by decide)).trans selSign
  have firstSource := (keptFirst 18#5 (by decide) (by decide) (by decide) (by decide)).trans selSource
  by_cases hit : ofLE (testValue y) = ofLE (positiveValue y)
  · have same := afterSelection.firstCondition.mpr hit
    refine ⟨first, _, selection.append firstPath, by simp only [List.length_append, observePolyCode_length]; decide +kernel, firstMem.trans memory, firstSP.trans stack, firstOutput, firstSign, firstSource, ?_, ?_⟩
    swap
    · simpa only [rootTestParts, if_pos hit, List.append_nil] using observed
    rw [firstEdge, if_pos same, firstSite, BitVec.add_assoc, selectedRoot, if_pos hit]
    rfl
  · have different := fun h => hit (afterSelection.firstCondition.mp h)
    have secondSite : first.pc = base + 344#64 := by
      rw [firstEdge, if_neg different, firstSite, BitVec.add_assoc]
      rfl
    have front := selection.append firstPath
    have secondPath := secondCheckSail (code.native front) secondSite
      (evenSite aligned (by decide) secondSite) (rights.preserved front.permissions) secondData
    have afterFirst : CandidateValues first y := afterSelection.memo firstMem firstSP
    obtain ⟨secondEdge, secondMem, secondSP⟩ := secondCheck_effect first
    change second.pc = first.pc + (if sameWords first 224 192 then 48#64 else 212#64) at secondEdge
    refine ⟨second, _, front.append secondPath, by simp only [List.length_append, observePolyCode_length]; decide +kernel, secondMem.trans (firstMem.trans memory),
      secondSP.trans (firstSP.trans stack),
      ((rootChecks_preserve first 8#5 (by decide) (by decide) (by decide) (by decide)).2).trans firstOutput,
      ((rootChecks_preserve first 9#5 (by decide) (by decide) (by decide) (by decide)).2).trans firstSign,
      ((rootChecks_preserve first 18#5 (by decide) (by decide) (by decide) (by decide)).2).trans firstSource, ?_, ?_⟩
    swap
    · have next := PublicTrace.single (PublicPart.localControl .second (by decide) (by decide)
        secondSite (firstSP.trans (stack.trans frame)))
      simpa only [rootTestParts, if_neg hit] using observed.append next
    rw [secondEdge, secondSite, selectedRoot, if_neg hit]
    by_cases eq : ofLE (testValue y) = ofLE (negativeValue y)
    · rw [if_pos eq, if_pos (afterFirst.secondCondition.mpr eq), BitVec.add_assoc]
      rfl
    · rw [if_neg eq, if_neg (fun h => eq (afterFirst.secondCondition.mp h)), BitVec.add_assoc]
      rfl

end Crypto.Ed25519.PointDecode.RISCV64
