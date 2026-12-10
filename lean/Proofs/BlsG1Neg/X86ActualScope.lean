import Proofs.BlsG1Neg.X86YDomain
import Proofs.BlsFpNeg.X86StandardEqual

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (wholePoint pointAt)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def frameRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 112#64, 112⟩
def returnRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def wrapperRegion (base : Val) : Region := ⟨base, 328⟩
def childBase (accelerated : Bool) (base : Val) : Val := base + BitVec.ofInt 64 (childDelta accelerated)
def childRegion (accelerated : Bool) (base : Val) : Region := ⟨childBase accelerated base, 147⟩
def constantRegion (accelerated : Bool) (base : Val) : Region :=
  ⟨childBase accelerated base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset, 48⟩
def scope (accelerated : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (childRegion accelerated base).Contains p ∨
    (constantRegion accelerated base).Contains p ∨ (wholePoint (xSource s)).Contains p ∨ (returnRegion s).Contains p
  exclusive p := (wholePoint (xDestination s)).Contains p ∨ (frameRegion s).Contains p

/-- Public disjoint G1-negation invocation for the exact x86 profile images. -/
structure Caller (accelerated : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  wrapperLoaded : loaded (image accelerated) base cpu
  childLoaded : loaded Crypto.BlsFpNeg.StandardImage.x86Instructions (childBase accelerated base) cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  sourceAligned : (xSource cpu).toNat % 8 = 0
  destinationAligned : (xDestination cpu).toNat % 8 = 0
  sourceExtent : (wholePoint (xSource cpu)).Valid
  destinationExtent : (wholePoint (xDestination cpu)).Valid
  frameExtent : (frameRegion cpu).Valid
  returnExtent : (returnRegion cpu).Valid
  wrapperExtent : (wrapperRegion base).Valid
  childExtent : (childRegion accelerated base).Valid
  constantExtent : (constantRegion accelerated base).Valid
  point : Crypto.BlsG1Neg.Valid (pointAt (byteView cpu.mem) (xSource cpu))
  constants : Crypto.BlsFpNeg.X86_64.Standard.memoryWords cpu (constantRegion accelerated base).base = Crypto.BlsFpNeg.modulusWords
  disjoint : (wholePoint (xSource cpu)).Disjoint (wholePoint (xDestination cpu))
  frameDestination : (frameRegion cpu).Disjoint (wholePoint (xDestination cpu))
  separation : ∀ p, (scope accelerated base cpu).shared p → ¬(scope accelerated base cpu).exclusive p
  permitsCode : ∀ p, (wrapperRegion base).Contains p ∨ (childRegion accelerated base).Contains p →
    canonical p = true ∧ authority.executable p
  permitsRead : ∀ p, (wholePoint (xSource cpu)).Contains p ∨ (returnRegion cpu).Contains p ∨
    (frameRegion cpu).Contains p ∨ (constantRegion accelerated base).Contains p →
    canonical p = true ∧ authority.readable p
  permitsWrite : ∀ p, (scope accelerated base cpu).exclusive p → canonical p = true ∧ authority.writable p

structure Invocation (accelerated : Bool) (base : Val) extends Caller accelerated base where
  permissions : ScopedAuthority (scope accelerated base cpu) authority
  nonWritableCode : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :=
  Crypto.X86_64.Environment (scope accelerated base c.cpu)

private theorem frame_piece_valid (s : Cpu) (valid : (frameRegion s).Valid)
    (off width : Nat) (positive : off < 112) (bound : off + width ≤ 112) :
    (⟨(frameRegion s).base + BitVec.ofNat 64 off, width⟩ : Region).Valid := by
  have n : (frameRegion s).base.toNat + 112 ≤ 2 ^ 64 := valid
  change ((frameRegion s).base + BitVec.ofNat 64 off).toNat + width ≤ 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (frameRegion s).base.toNat + off < 2 ^ 64)]
  omega

theorem frame_piece_inside (s : Cpu) (valid : (frameRegion s).Valid)
    (off width : Nat) (positive : off < 112) (bound : off + width ≤ 112) (p : Val)
    (inside : (⟨(frameRegion s).base + BitVec.ofNat 64 off, width⟩ : Region).Contains p) :
    (frameRegion s).Contains p := by
  have n : (frameRegion s).base.toNat + 112 ≤ 2 ^ 64 := valid
  change ((frameRegion s).base + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧
    p.toNat < ((frameRegion s).base + BitVec.ofNat 64 off).toNat + width at inside
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (frameRegion s).base.toNat + off < 2 ^ 64)] at inside
  change (frameRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion s).base.toNat + 112
  omega

theorem stage_frame (s : Cpu) : stageAddress s = (frameRegion s).base + 8#64 := by
  simp only [stageAddress, frameRegion]
  bv_decide
theorem saved_frame (s : Cpu) : savedAddress s = (frameRegion s).base + 64#64 := by
  simp only [savedAddress, frameRegion, Crypto.HMACSHA256.X86_64.savedBase]
  bv_decide
theorem link_frame (s : Cpu) : linkAddress s = (frameRegion s).base := rfl

set_option maxRecDepth 8192 in
theorem Invocation.yDomain {accelerated : Bool} {base : Val} (c : Invocation accelerated base) : YDomain c.cpu := by
  let s := c.cpu
  have validSrc (i : Fin 3) : (Crypto.BlsG1Neg.copyRegion
      (Crypto.BlsG1Neg.ARM64.coordinate (xSource s) i) 6).Valid := by
    simpa [Crypto.BlsG1Neg.copyRegion, Crypto.BlsG1Neg.ARM64.coordinateRegion] using
      Crypto.BlsG1Neg.ARM64.coordinate_valid c.sourceExtent i
  have validDst (i : Fin 3) : (Crypto.BlsG1Neg.copyRegion
      (Crypto.BlsG1Neg.ARM64.coordinate (xDestination s) i) 6).Valid := by
    simpa [Crypto.BlsG1Neg.copyRegion, Crypto.BlsG1Neg.ARM64.coordinateRegion] using
      Crypto.BlsG1Neg.ARM64.coordinate_valid c.destinationExtent i
  have srcDst (i j : Fin 3) : (Crypto.BlsG1Neg.copyRegion
      (Crypto.BlsG1Neg.ARM64.coordinate (xSource s) i) 6).Disjoint
      (Crypto.BlsG1Neg.copyRegion (Crypto.BlsG1Neg.ARM64.coordinate (xDestination s) j) 6) := by
    intro p both
    apply c.disjoint p
    exact ⟨Crypto.BlsG1Neg.ARM64.coordinate_inside c.sourceExtent i both.1,
      Crypto.BlsG1Neg.ARM64.coordinate_inside c.destinationExtent j both.2⟩
  have frameValid (off width : Nat) (positive : off < 112) (bound : off + width ≤ 112) :
      (⟨(frameRegion s).base + BitVec.ofNat 64 off, width⟩ : Region).Valid :=
    frame_piece_valid s c.frameExtent off width positive bound
  have sourceFrame (i : Fin 3) (off width : Nat) (positive : off < 112) (bound : off + width ≤ 112) :
      (Crypto.BlsG1Neg.copyRegion (Crypto.BlsG1Neg.ARM64.coordinate (xSource s) i) 6).Disjoint
      (⟨(frameRegion s).base + BitVec.ofNat 64 off, width⟩ : Region) := by
    intro p both
    have source := Crypto.BlsG1Neg.ARM64.coordinate_inside c.sourceExtent i both.1
    have frame := frame_piece_inside s c.frameExtent off width positive bound p both.2
    exact c.separation p (.inr (.inr (.inr (.inl source)))) (.inr frame)
  have stageLink : (Crypto.BlsG1Neg.copyRegion (stageAddress s) 6).Disjoint
      (⟨linkAddress s, 8⟩ : Region) := by
    intro p both
    have n : (frameRegion s).base.toNat + 112 ≤ 2^64 := c.frameExtent
    rw [stage_frame, link_frame] at both
    change (((frameRegion s).base + 8#64).toNat ≤ p.toNat ∧
        p.toNat < ((frameRegion s).base + 8#64).toNat + 48) ∧
        ((frameRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion s).base.toNat + 8) at both
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)] at both
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, stageLink⟩
  · simpa [xSource, Crypto.BlsG1Neg.ARM64.coordinate, Crypto.BlsG1Neg.copyRegion] using validSrc 0
  · simpa [xDestination, Crypto.BlsG1Neg.ARM64.coordinate, Crypto.BlsG1Neg.copyRegion] using validDst 0
  · simpa [zSource, xSource, Crypto.BlsG1Neg.ARM64.coordinate] using validSrc 2
  · simpa [zDestination, xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using validDst 2
  · simpa [ySource, xSource, Crypto.BlsG1Neg.ARM64.coordinate] using validSrc 1
  · simpa [stage_frame, Crypto.BlsG1Neg.copyRegion] using frameValid 8 48 (by decide) (by decide)
  · simpa [saved_frame, Crypto.BlsG1Neg.copyRegion] using frameValid 64 48 (by decide) (by decide)
  · simpa [link_frame] using frameValid 0 8 (by decide) (by decide)
  · simpa [xSource, xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using srcDst 0 0
  · simpa [zSource, zDestination, xSource, xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using srcDst 2 2
  · simpa [ySource, xSource, stage_frame, Crypto.BlsG1Neg.ARM64.coordinate, Crypto.BlsG1Neg.copyRegion] using sourceFrame 1 8 48 (by decide) (by decide)
  · simpa [ySource, xSource, xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using srcDst 1 0
  · simpa [ySource, zDestination, xSource, xDestination, Crypto.BlsG1Neg.ARM64.coordinate] using srcDst 1 2
  · simpa [ySource, xSource, saved_frame, Crypto.BlsG1Neg.ARM64.coordinate, Crypto.BlsG1Neg.copyRegion] using sourceFrame 1 64 48 (by decide) (by decide)

#print axioms Invocation.yDomain
end Crypto.BlsG1Neg.X86Profiles
