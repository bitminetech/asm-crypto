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
def stageAddress (s : Cpu) : Val := s.regs.get .rsp - 104#64
def linkAddress (s : Cpu) : Val := s.regs.get .rsp - 112#64
def savedAddress (s : Cpu) : Val := Crypto.HMACSHA256.X86_64.savedBase s

/-- Region obligations for preserving Y through the wrapper and direct call.
    They are consequences to establish from the final disjoint invocation contract. -/
structure YDomain (s : Cpu) : Prop where
  xSrcValid : (copyRegion (xSource s) 6).Valid
  xDstValid : (copyRegion (xDestination s) 6).Valid
  zSrcValid : (copyRegion (zSource s) 6).Valid
  zDstValid : (copyRegion (zDestination s) 6).Valid
  yValid : (copyRegion (ySource s) 6).Valid
  stageValid : (copyRegion (stageAddress s) 6).Valid
  savedValid : (copyRegion (savedAddress s) 6).Valid
  linkValid : (⟨linkAddress s, 8⟩ : Region).Valid
  xDisjoint : (copyRegion (xSource s) 6).Disjoint (copyRegion (xDestination s) 6)
  zDisjoint : (copyRegion (zSource s) 6).Disjoint (copyRegion (zDestination s) 6)
  yStage : (copyRegion (ySource s) 6).Disjoint (copyRegion (stageAddress s) 6)
  yX : (copyRegion (ySource s) 6).Disjoint (copyRegion (xDestination s) 6)
  yZ : (copyRegion (ySource s) 6).Disjoint (copyRegion (zDestination s) 6)
  ySaved : (copyRegion (ySource s) 6).Disjoint (copyRegion (savedAddress s) 6)
  stageLink : (copyRegion (stageAddress s) 6).Disjoint (⟨linkAddress s, 8⟩ : Region)

theorem y_before_child (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true)
    (domain : YDomain s) : memoryWords (called accelerated s) (stageAddress s) = memoryWords s (ySource s) := by
  have saved := push_preserves_words s (ySource s) domain.yValid domain.savedValid domain.ySaved
  have prepared := prepared_y s live domain.xSrcValid domain.xDstValid domain.zSrcValid domain.zDstValid
    domain.yValid domain.stageValid domain.xDisjoint domain.zDisjoint domain.yStage domain.yX domain.yZ saved
  exact called_y accelerated base s pc live target domain.stageValid domain.linkValid domain.stageLink prepared

#print axioms y_before_child
end Crypto.BlsG1Neg.X86Profiles
