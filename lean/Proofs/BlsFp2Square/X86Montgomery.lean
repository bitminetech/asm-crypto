import Proofs.BlsFp2Square.X86Linked
import Proofs.BlsFpMul.X86Access

namespace Crypto.BlsFp2Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

abbrev MontgomeryResult := Crypto.BlsFpMul.X86_64.NativeResult

theorem execute_montgomery {start curr : Cpu} {authority : Authority}
    (mapping : Placed start curr authority)
    (input : Crypto.BlsFpMul.X86_64.Inputs curr (Image.address start .montgomery))
    (allowed : Crypto.BlsFpMul.X86_64.CallGrants authority (Image.address start .montgomery) curr)
    (stack : (Crypto.BlsFpMul.X86_64.stackRegion curr).Valid)
    (result : (Crypto.BlsFpMul.X86_64.resultRegion curr).Valid)
    (apart : (Crypto.BlsFpMul.X86_64.stackRegion curr).Disjoint (Crypto.BlsFpMul.X86_64.resultRegion curr))
    (link : canonical (curr.mem.readSize .q (curr.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpMul.X86_64.code curr
    ∃ (events : List Event) (words : Crypto.BlsFpNeg.Words),
      Path start authority curr events out ∧ MontgomeryResult curr out words ∧
        events = Crypto.BlsFpMul.X86_64.observe Crypto.BlsFpMul.X86_64.code curr := by
  let base := Image.address start .montgomery
  have native := Crypto.BlsFpMul.X86_64.native_result curr base input stack result apart link
  obtain ⟨events, run⟩ := Crypto.BlsFpMul.X86_64.fragment_replay
    (off := 0) Crypto.BlsFpMul.X86_64.image_checked (by simpa using input.entry)
    (mapping.image .montgomery) (mapping.code .montgomery) (Crypto.BlsFpMul.X86_64.call_grants input allowed) native.live
  exact ⟨events, _, by simpa only [List.append_nil] using Path.montgomery run (.nil _), native, run.observes⟩

end Crypto.BlsFp2Square.X86_64
