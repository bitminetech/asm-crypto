import Proofs.BlsG2Neg.X86Ready
import Proofs.BlsFp2Neg.X86Run

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsFp2Neg.X86_64 (Boundary Grants Placed)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)

local notation "childDst" => Crypto.BlsFp2Neg.X86_64.destination
local notation "childSrc" => Crypto.BlsFp2Neg.X86_64.left
local notation "childStack" => Crypto.BlsFp2Neg.X86_64.scratch
local notation "childLink" => Crypto.BlsFp2Neg.X86_64.outerLink
local notation "childPool" => Crypto.BlsFp2Neg.X86_64.modulusTable

def afterFp2 (s : Cpu) : Cpu := Crypto.BlsFp2Neg.X86_64.fullRun (called s)

theorem Ready.destinationRegion {base : Val} {c : Invocation base} (r : Ready c) :
    childDst (called c.cpu) = coordinateRegion (X86_64.destination c.cpu) 1 := by
  unfold Crypto.BlsFp2Neg.X86_64.destination coordinateRegion
  rw [r.destination]

theorem Ready.sourceRegion {base : Val} {c : Invocation base} (r : Ready c) :
    childSrc (called c.cpu) = coordinateRegion (X86_64.source c.cpu) 1 := by
  unfold Crypto.BlsFp2Neg.X86_64.left coordinateRegion
  rw [r.source]

theorem Ready.poolRegion {base : Val} {c : Invocation base} (r : Ready c) :
    childPool (called c.cpu) = fpModulus base := by
  unfold Crypto.BlsFp2Neg.X86_64.modulusTable fpModulus Crypto.BlsFpNeg.X86_64.constantRegion Image.address
  rw [r.pc]

theorem Ready.scratchRegion {base : Val} {c : Invocation base} (r : Ready c) :
    childStack (called c.cpu) = ⟨(frameRegion c.cpu).base, 64⟩ := by
  unfold Crypto.BlsFp2Neg.X86_64.scratch frameRegion
  rw [r.stack, BitVec.sub_sub]
  rfl

theorem Ready.linkRegion {base : Val} {c : Invocation base} (r : Ready c) :
    childLink (called c.cpu) = ⟨X86_64.stack c.cpu - 64#64, 8⟩ := by
  unfold Crypto.BlsFp2Neg.X86_64.outerLink
  rw [r.stack]

theorem Ready.scratchInside {base : Val} {c : Invocation base} (r : Ready c) {p : Val}
    (inside : (childStack (called c.cpu)).Contains p) : (frameRegion c.cpu).Contains p := by
  rw [r.scratchRegion] at inside
  change (frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 64 at inside
  change (frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 128
  omega

theorem Ready.linkInside {base : Val} {c : Invocation base} (r : Ready c) {p : Val}
    (inside : (childLink (called c.cpu)).Contains p) : (frameRegion c.cpu).Contains p := by
  rw [r.linkRegion] at inside
  exact c.call_slot_inside inside

set_option maxRecDepth 8192 in
private theorem child_boundary {base : Val} {c : Invocation base} (r : Ready c) : Boundary (called c.cpu) := by
  have target : canonical (Crypto.BlsFp2Neg.X86_64.calleeAddr (called c.cpu).rip) = true := by
    rw [r.pc]
    have grant := (c.codeRights .coefficient).code 0 (by decide +kernel)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant.1
  have innerReturn (high : Bool) : canonical (Crypto.BlsFp2Neg.X86_64.resume (called c.cpu).rip high) = true := by
    rw [r.pc]
    have grant := (c.codeRights .callee).code (Crypto.BlsFp2Neg.X86_64.callOffset high + 5)
      (by cases high <;> decide +kernel)
    exact grant.1
  have linkCanonical : canonical ((called c.cpu).mem.readSize .q (childLink (called c.cpu)).base) = true := by
    change canonical ((called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp)) = true
    rw [r.link]
    exact c.resume_canonical
  have scratchValid : (childStack (called c.cpu)).Valid := by
    rw [r.scratchRegion]
    have valid := c.frameExtent
    change (frameRegion c.cpu).base.toNat + 128 ≤ 2 ^ 64 at valid
    change (frameRegion c.cpu).base.toNat + 64 ≤ 2 ^ 64
    omega
  have scratchLink : (childStack (called c.cpu)).Disjoint (childLink (called c.cpu)) := by
    intro p both
    rw [r.scratchRegion, r.linkRegion] at both
    change ((frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 64) ∧
      ((stack c.cpu - 64#64).toNat ≤ p.toNat ∧ p.toNat < (stack c.cpu - 64#64).toNat + 8) at both
    rw [c.frameAddress, c.callAddress] at both
    have := c.stackRoom
    omega
  have scratchSrc : (childStack (called c.cpu)).Disjoint (childSrc (called c.cpu)) := by
    rw [r.sourceRegion]
    exact fun p both => c.frameSource p ⟨r.scratchInside both.1, coordinate_inside c.sourceExtent 1 both.2⟩
  have scratchDst : (childStack (called c.cpu)).Disjoint (childDst (called c.cpu)) := by
    rw [r.destinationRegion]
    exact fun p both => c.frameDestination p ⟨r.scratchInside both.1, coordinate_inside c.destinationExtent 1 both.2⟩
  have scratchPool : (childStack (called c.cpu)).Disjoint (childPool (called c.cpu)) := by
    rw [r.poolRegion]
    exact fun p both => c.separation p (.inr (.inl both.2)) (.inr (r.scratchInside both.1))
  have dstPool : (childDst (called c.cpu)).Disjoint (childPool (called c.cpu)) := by
    rw [r.destinationRegion, r.poolRegion]
    exact fun p both => c.separation p (.inr (.inl both.2)) (.inl (coordinate_inside c.destinationExtent 1 both.1))
  have dstLink : (childDst (called c.cpu)).Disjoint (childLink (called c.cpu)) := by
    rw [r.destinationRegion]
    exact fun p both => c.frameDestination p ⟨r.linkInside both.2, coordinate_inside c.destinationExtent 1 both.1⟩
  have leftAlias : (childDst (called c.cpu)).base = (childSrc (called c.cpu)).base ∨
      (childDst (called c.cpu)).Disjoint (childSrc (called c.cpu)) := by
    rw [r.destinationRegion, r.sourceRegion]
    change coordinate (X86_64.destination c.cpu) 1 = coordinate (X86_64.source c.cpu) 1 ∨
      (coordinateRegion (X86_64.destination c.cpu) 1).Disjoint (coordinateRegion (X86_64.source c.cpu) 1)
    exact (coordinate_alias c.sourceExtent c.destinationExtent c.sameOrDisjoint 1).imp Eq.symm
      (fun separate p both => separate p ⟨both.2, both.1⟩)
  refine ⟨r.live, target, innerReturn false, innerReturn true, linkCanonical, ?_, ?_, ?_, scratchValid,
    ?_, scratchSrc, scratchDst, scratchPool, scratchLink, dstPool, dstLink, leftAlias, ?_, ?_⟩
  · rw [r.destinationRegion]
    exact coordinate_valid c.destinationExtent 1
  · rw [r.sourceRegion]
    exact coordinate_valid c.sourceExtent 1
  · rw [r.poolRegion]
    exact c.fpModulusExtent
  · rw [r.linkRegion]
    exact c.call_slot
  · have readMatches : Crypto.BlsFp2Neg.X86_64.readCoefficients (called c.cpu) (childSrc (called c.cpu)).base =
        readCoefficients (byteView (called c.cpu).mem) ((called c.cpu).regs.get .rsi) := by
      unfold Crypto.BlsFp2Neg.X86_64.readCoefficients Crypto.BlsFp2Neg.X86_64.left readCoefficients
      rw [memoryWords_view, memoryWords_view]
    rw [readMatches]
    exact r.canonical
  · rw [r.poolRegion]
    exact r.pool

theorem Ready.grants {base : Val} {c : Invocation base} (r : Ready c) : Grants (called c.cpu) c.authority := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r.sourceRegion]
    exact fun p h => c.permitsRead p (.inl (coordinate_inside c.sourceExtent 1 h))
  · rw [r.poolRegion]
    exact fun p h => c.permitsRead p (.inr (.inr (.inr h)))
  · exact fun p h => c.permitsRead p (.inr (.inr (.inl (r.scratchInside h))))
  · exact fun p h => c.permitsWrite p (.inr (r.scratchInside h))
  · rw [r.destinationRegion]
    exact fun p h => c.permitsWrite p (.inl (coordinate_inside c.destinationExtent 1 h))
  · exact fun p h => c.permitsRead p (.inr (.inr (.inl (r.linkInside h))))

theorem Ready.boundary {base : Val} {c : Invocation base} (r : Ready c) : Boundary (called c.cpu) :=
  child_boundary r

end Crypto.BlsG2Neg.X86_64
