import Proofs.BlsG1AddAffine.X86Resources
import Proofs.BlsFpMul.X86Access

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)

abbrev MontgomeryResult := Crypto.BlsFpMul.X86_64.NativeResult

theorem execute_montgomery {base : Val} {curr : Cpu} {authority : Authority}
    (mapping : loaded Crypto.BlsFpMul.x86Instructions (Image.mul.address base) curr)
    (code : CodeAuthority Crypto.BlsFpMul.x86Instructions (Image.mul.address base) authority)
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
  let leaf := Image.mul.address base
  have native := Crypto.BlsFpMul.X86_64.native_result curr leaf input stack result apart link
  obtain ⟨events, run⟩ := Crypto.BlsFpMul.X86_64.fragment_replay
    (off := 0) Crypto.BlsFpMul.X86_64.image_checked (by simpa using input.entry)
    mapping code (Crypto.BlsFpMul.X86_64.call_grants input allowed) native.live
  have same : Image.mul.address base = BlsG1Double.X86_64.Image.mul.address (Image.double.address base) :=
    child_address base .mul
  exact ⟨events, _, lift_double (BlsG1Double.X86_64.lift_mul (base := Image.double.address base) (same ▸ run)), native, run.observes⟩

end Crypto.BlsG1AddAffine.X86_64
