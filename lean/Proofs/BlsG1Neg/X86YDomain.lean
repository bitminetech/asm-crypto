import Proofs.BlsG1Neg.X86ChildAgreement

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsFpNeg.X86_64.Standard (memoryWords)

def xSource (s : Cpu) : Val := s.regs.get .rdi
def xDestination (s : Cpu) : Val := s.regs.get .rsi
def zSource (s : Cpu) : Val := s.regs.get .rdi + 96#64
def zDestination (s : Cpu) : Val := s.regs.get .rsi + 96#64
def ySource (s : Cpu) : Val := s.regs.get .rdi + 48#64
def stageAddress (s : Cpu) : Val := s.regs.get .rsp - 56#64
def linkAddress (s : Cpu) : Val := s.regs.get .rsp - 64#64

/-- Region obligations for preserving Y through the wrapper and direct call.
    They are consequences to establish from the final disjoint invocation contract. -/
structure YDomain (s : Cpu) : Prop where
  xSrcValid : (copyRegion (xSource s) 6).Valid
  xDstValid : (copyRegion (xDestination s) 6).Valid
  zSrcValid : (copyRegion (zSource s) 6).Valid
  zDstValid : (copyRegion (zDestination s) 6).Valid
  yValid : (copyRegion (ySource s) 6).Valid
  stageValid : (copyRegion (stageAddress s) 6).Valid
  linkValid : (⟨linkAddress s, 8⟩ : Region).Valid
  xDisjoint : (copyRegion (xSource s) 6).Disjoint (copyRegion (xDestination s) 6)
  zDisjoint : (copyRegion (zSource s) 6).Disjoint (copyRegion (zDestination s) 6)
  yStage : (copyRegion (ySource s) 6).Disjoint (copyRegion (stageAddress s) 6)
  yX : (copyRegion (ySource s) 6).Disjoint (copyRegion (xDestination s) 6)
  yZ : (copyRegion (ySource s) 6).Disjoint (copyRegion (zDestination s) 6)
  stageLink : (copyRegion (stageAddress s) 6).Disjoint (⟨linkAddress s, 8⟩ : Region)

theorem y_before_child (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true)
    (domain : YDomain s) : memoryWords (called accelerated s) (stageAddress s) = memoryWords s (ySource s) := by
  have prepared := prepared_y s live domain.xSrcValid domain.xDstValid domain.zSrcValid domain.zDstValid
    domain.yValid domain.stageValid domain.xDisjoint domain.zDisjoint domain.yStage domain.yX domain.yZ rfl
  exact called_y accelerated base s pc live target domain.stageValid domain.linkValid domain.stageLink prepared

theorem child_y_effect (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true)
    (resume : canonical (base + 291#64) = true)
    (constant : memoryWords (called accelerated s)
      ((base + BitVec.ofInt 64 (childDelta accelerated)) +
        BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) = Crypto.BlsFpNeg.modulusWords)
    (valid : (memoryWords s (ySource s)).value < Crypto.BlsFpNeg.modulus)
    (apart : ∀ i : Fin 8,
      48 ≤ (linkAddress s + BitVec.ofNat 64 i.val - (s.regs.get .rsi + 48#64)).toNat)
    (domain : YDomain s) :
    let original := memoryWords s (ySource s)
    let out := afterFp accelerated s
    Crypto.X86_64.byteView out.mem = Crypto.BlsFpNeg.X86_64.Standard.writeWords
      (Crypto.X86_64.byteView (called accelerated s).mem)
      (s.regs.get .rsi + 48#64) (Crypto.BlsFpNeg.negateWords original) ∧
    out.ms = none ∧ out.rip = base + 291#64 ∧ out.regs.get .rsp = stageAddress s ∧
    out.regs.get .rax = 0#64 ∧ (Crypto.BlsFpNeg.negateWords original).value =
      Crypto.BlsFpNeg.ethlibReference original.bytes :=
  child_agreement accelerated base s pc live target resume constant
    (y_before_child accelerated base s pc live target domain) valid apart

#print axioms child_y_effect
#print axioms y_before_child
end Crypto.BlsG1Neg.X86Profiles
