import Proofs.BlsG1Add.X86StandardResources
import Proofs.BlsFpMul.X86StandardCall

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.BlsG1Add.X86_64
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)

abbrev MontgomeryResult := Crypto.BlsFpMul.X86_64.StandardCall.NativeResult

theorem execute_montgomery {base : Val} {curr : Cpu} {authority : Authority}
    (mapping : loaded Crypto.BlsFpMul.Standard.x86Instructions (Image.mul.address base) curr)
    (code : CodeAuthority Crypto.BlsFpMul.Standard.x86Instructions (Image.mul.address base) authority)
    (input : Crypto.BlsFpMul.X86_64.StandardCall.Inputs curr (Image.mul.address base))
    (allowed : Crypto.BlsFpMul.X86_64.StandardCall.CallGrants authority (Image.mul.address base) curr)
    (stack : (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion curr).Valid)
    (result : (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion curr).Valid)
    (apart : (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion curr).Disjoint (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion curr))
    (link : canonical (curr.mem.readSize .q (curr.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode curr
    ∃ (events : List Event) (words : Crypto.BlsFpNeg.Words),
      LinkedReplay (family base) authority curr events out ∧ MontgomeryResult curr out words ∧
        events = Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode curr := by
  let leaf := Image.mul.address base
  have native := Crypto.BlsFpMul.X86_64.StandardCall.native_result curr leaf input stack result apart link
  obtain ⟨events, run⟩ := Crypto.BlsFpMul.X86_64.StandardCall.fragment_replay
    (off := 0) Crypto.BlsFpMul.X86_64.StandardCall.image_checked (by simpa using input.entry)
    mapping code (Crypto.BlsFpMul.X86_64.StandardCall.call_grants input allowed) native.live
  exact ⟨events, _, lift_mul run, native, run.observes⟩

end Crypto.BlsG1Add.Standard.X86_64
