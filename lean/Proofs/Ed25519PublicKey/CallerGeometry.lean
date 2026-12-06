import Proofs.Ed25519PublicKey.LinkedScope

namespace Crypto.Ed25519.PublicKey

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion_valid)

structure CallerGeometry (profile : LinkedProfile) (base sp seed output : BitVec 64) : Prop where
  available : privateStackBytes profile ≤ sp.toNat
  seedValid : (seedRegion seed).Valid
  outputValid : (outputRegion output).Valid
  outputApart : (seedRegion seed).Disjoint (outputRegion output)
  stackSeed : (stackAllocation profile sp).Disjoint (seedRegion seed)
  stackOutput : (stackAllocation profile sp).Disjoint (outputRegion output)
  returnValid : (incomingReturn profile sp).Valid
  returnSeed : (incomingReturn profile sp).Disjoint (seedRegion seed)
  returnOutput : (incomingReturn profile sp).Disjoint (outputRegion output)
  textExtent : ∀ routine, (routineRegion profile base routine).Valid
  literalExtent : ∀ pool, (literalRegion profile base pool).Valid
  textStack : ∀ routine, (routineRegion profile base routine).Disjoint (stackAllocation profile sp)
  textOutput : ∀ routine, (routineRegion profile base routine).Disjoint (outputRegion output)
  literalStack : ∀ pool, (literalRegion profile base pool).Disjoint (stackAllocation profile sp)
  literalOutput : ∀ pool, (literalRegion profile base pool).Disjoint (outputRegion output)

theorem CallerGeometry.stackValid {profile base sp seed output}
    (caller : CallerGeometry profile base sp seed output) : (stackAllocation profile sp).Valid :=
  stackRegion_valid _ _ caller.available

private theorem return_stack_disjoint {profile : LinkedProfile} {sp : BitVec 64}
    (available : privateStackBytes profile ≤ sp.toNat) :
    (incomingReturn profile sp).Disjoint (stackAllocation profile sp) := by
  have ending := Crypto.HMACSHA256.frame_base_end sp (privateStackBytes profile) available
  intro p ⟨link, frame⟩
  have above : sp.toNat ≤ p.toNat := by
    cases profile <;> exact link.1
  have below : p.toNat < (sp - BitVec.ofNat 64 (privateStackBytes profile)).toNat +
      privateStackBytes profile := frame.2
  omega

theorem CallerGeometry.separates {profile base sp seed output}
    (caller : CallerGeometry profile base sp seed output) (p : BitVec 64)
    (held : (callScope profile base sp seed output).shared p) :
    ¬(callScope profile base sp seed output).exclusive p := by
  rintro (stack | dst)
  · rcases held with ⟨routine, text⟩ | ⟨pool, literal⟩ | input | link
    · exact caller.textStack routine p ⟨text, stack⟩
    · exact caller.literalStack pool p ⟨literal, stack⟩
    · exact caller.stackSeed p ⟨stack, input⟩
    · exact return_stack_disjoint caller.available p ⟨link, stack⟩
  · rcases held with ⟨routine, text⟩ | ⟨pool, literal⟩ | input | link
    · exact caller.textOutput routine p ⟨text, dst⟩
    · exact caller.literalOutput pool p ⟨literal, dst⟩
    · exact caller.outputApart p ⟨input, dst⟩
    · exact caller.returnOutput p ⟨link, dst⟩

end Crypto.Ed25519.PublicKey
