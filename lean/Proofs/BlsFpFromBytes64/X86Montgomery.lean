import Proofs.BlsFpFromBytes64.X86Family
import Proofs.BlsFpMul.X86Access

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)

abbrev MontgomeryResult := Crypto.BlsFpMul.X86_64.NativeResult

theorem execute_montgomery {base : Val} {curr : Cpu} {authority : Authority}
    (loaded : Crypto.BlsFpMul.X86_64.loaded (Image.mul.address base) curr)
    (code : CodeAuthority Image.mul.bytes (Image.mul.address base) authority)
    (input : Crypto.BlsFpMul.X86_64.Inputs curr (Image.mul.address base))
    (allowed : Crypto.BlsFpMul.X86_64.CallGrants authority (Image.mul.address base) curr)
    (stack : (Crypto.BlsFpMul.X86_64.stackRegion curr).Valid)
    (result : (Crypto.BlsFpMul.X86_64.resultRegion curr).Valid)
    (apart : (Crypto.BlsFpMul.X86_64.stackRegion curr).Disjoint (Crypto.BlsFpMul.X86_64.resultRegion curr))
    (link : canonical (curr.mem.readSize .q (curr.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpMul.X86_64.code curr
    ∃ (events : List Event) (words : Crypto.BlsFpNeg.Words),
      LinkedReplay (family base) authority curr events out ∧ MontgomeryResult curr out words ∧
        events = Crypto.BlsFpMul.X86_64.observe Crypto.BlsFpMul.X86_64.code curr := by
  have native := Crypto.BlsFpMul.X86_64.native_result curr _ input stack result apart link
  obtain ⟨events, run⟩ := Crypto.BlsFpMul.X86_64.fragment_replay (off := 0)
    Crypto.BlsFpMul.X86_64.image_checked (by simpa using input.entry) loaded code
    (Crypto.BlsFpMul.X86_64.call_grants input allowed) native.live
  exact ⟨events, _, mul_family run, native, run.observes⟩

end Crypto.BlsFpFromBytes64.X86_64
