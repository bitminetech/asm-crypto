import Proofs.BlsFpFromBytes64.X86Family

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)

open Crypto.BlsFpMul.X86_64

private theorem baseline_inputs {s : Cpu} {base : Val} (input : MontgomeryInputs .baseline s base) :
    StandardCall.Inputs s base := by
  refine ⟨input.live, input.entry, input.pool, ?_, ?_⟩
  · rw [StandardCall.constantWord, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact input.inverse
  · rw [StandardCall.pack_words]
    exact input.right

private theorem adx_inputs {s : Cpu} {base : Val} (input : MontgomeryInputs .adx s base) :
    ADX.Inputs s base := by
  refine ⟨input.live, input.entry, input.pool, ?_, ?_⟩
  · rw [ADX.constantWord, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact input.inverse
  · rw [ADX.pack_words]
    exact input.right

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem mul_public_trace {profile : Profile} {s t : Cpu} {base : Val}
    (a : MontgomeryInputs profile s base) (b : MontgomeryInputs profile t base)
    (same : StandardCall.PublicPointers s t) :
    profile.observeMul profile.mulCode s = profile.observeMul profile.mulCode t := by
  cases profile
  · exact StandardCall.public_trace (baseline_inputs a) (baseline_inputs b) same
  · exact ADX.public_trace (adx_inputs a) (adx_inputs b)
      ⟨same.stack, same.result, same.left, same.right⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem execute_montgomery {profile : Profile} {base : Val} {curr : Cpu} {authority : Authority}
    (loaded : loaded (Image.mul.bytes profile) (Image.mul.address base) curr)
    (code : CodeAuthority (Image.mul.bytes profile) (Image.mul.address base) authority)
    (input : MontgomeryInputs profile curr (Image.mul.address base))
    (allowed : MontgomeryGrants profile authority (Image.mul.address base) curr)
    (stack : (StandardCall.stackRegion curr).Valid) (result : (StandardCall.resultRegion curr).Valid)
    (apart : (StandardCall.stackRegion curr).Disjoint (StandardCall.resultRegion curr))
    (link : canonical (curr.mem.readSize .q (curr.regs.get .rsp)) = true) :
    let out := execute profile.mulCode curr
    ∃ (events : List Event) (words : Crypto.BlsFpNeg.Words),
      LinkedReplay (family profile base) authority curr events out ∧ MontgomeryResult curr out words ∧
        events = profile.observeMul profile.mulCode curr := by
  cases profile
  · have can := baseline_inputs input
    have grants : StandardCall.CallGrants authority (Image.mul.address base) curr :=
      ⟨allowed.left, allowed.right, allowed.result, allowed.scratchRead, allowed.scratchWrite, allowed.link, allowed.pool⟩
    have native := StandardCall.native_result curr _ can stack result apart link
    obtain ⟨events, run⟩ := StandardCall.fragment_replay (off := 0)
      StandardCall.image_checked (by simpa using input.entry) loaded code
      (StandardCall.call_grants can grants) native.live
    refine ⟨events, _, mul_family run, ⟨native.memory, native.live, native.returns, native.stack, native.rbx, ?_⟩, run.observes⟩
    simpa only [StandardCall.pack_words] using native.value
  · have can := adx_inputs input
    have grants : ADX.CallGrants authority (Image.mul.address base) curr :=
      ⟨allowed.left, allowed.right, allowed.result, allowed.scratchRead, allowed.scratchWrite, allowed.link, allowed.pool⟩
    have native := ADX.native_result curr _ can stack result apart link
    obtain ⟨events, run⟩ := ADX.fragment_replay (off := 0)
      ADX.image_checked (by simpa using input.entry) loaded code
      (ADX.call_grants can grants) native.live
    refine ⟨events, _, adx_family run, ⟨native.memory, native.live, native.returns, native.stack, native.rbx, ?_⟩, run.observes⟩
    simpa only [ADX.pack_words] using native.value

end Crypto.BlsFpFromBytes64.X86_64
