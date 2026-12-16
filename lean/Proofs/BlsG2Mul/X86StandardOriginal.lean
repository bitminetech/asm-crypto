import Proofs.BlsG2Mul.X86StandardResources

set_option autoImplicit false

namespace Crypto.BlsG2Mul.Standard.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsFp6Mul.X86_64 (Subset)

def clippedAuthority (base : Val) (s : Cpu) (a : Authority) : Authority :=
  ⟨fun p => a.readable p ∧ (scopeAt base s).protected p,
   fun p => a.writable p ∧ (scopeAt base s).exclusive p,
   fun p => a.executable p ∧ ∃ image, (imageRegion s image).Contains p⟩

def clip {base : Val} (c : Resources base) : Invocation base := by
  let scope := scopeAt base c.cpu
  let auth := clippedAuthority base c.cpu c.authority
  have wx : ∀ p, auth.executable p → ¬auth.writable p := by
    intro p exec write
    obtain ⟨image, code⟩ := exec.2
    exact write.2.elim (fun h => c.outCode image p ⟨h, code⟩)
      (fun h => c.stackCode image p ⟨h, code⟩)
  exact {
    toResources := { c with
      authority := auth
      executeCode := fun image i fit =>
        ⟨(c.executeCode image i fit).1, (c.executeCode image i fit).2,
          image, caller_region_contains_offset _ (c.codeExtent image) i fit⟩
      readSource := fun p read => ⟨(c.readSource p read).1,(c.readSource p read).2,
        .inl (.inr (.inr (.inr (.inr (.inl read)))))⟩
      readScalar := fun p read => ⟨(c.readScalar p read).1,(c.readScalar p read).2,
        .inl (.inr (.inr (.inr (.inr (.inr read)))))⟩
      readOutput := fun p read => ⟨(c.readOutput p read).1,(c.readOutput p read).2,.inr (.inl read)⟩
      readOne := fun p read => ⟨(c.readOne p read).1,(c.readOne p read).2,.inl (.inr (.inr (.inl read)))⟩
      readStack := fun p read => ⟨(c.readStack p read).1, (c.readStack p read).2, .inr (.inr read)⟩
      readPool := fun p read => ⟨(c.readPool p read).1, (c.readPool p read).2, .inl (.inr (.inl ⟨.multiply, read⟩))⟩
      readArithmetic := fun op p read => ⟨(c.readArithmetic op p read).1, (c.readArithmetic op p read).2,
        .inl (.inr (.inl ⟨op, read⟩))⟩
      readLink := fun p read => ⟨(c.readLink p read).1, (c.readLink p read).2, .inl (.inr (.inr (.inr (.inl read))))⟩
      writeStack := fun p write => ⟨(c.writeStack p write).1,(c.writeStack p write).2,.inr write⟩
      writeOutput := fun p write => ⟨(c.writeOutput p write).1,(c.writeOutput p write).2,.inl write⟩ }
    codeRights := fun image => ⟨fun i fit =>
      ⟨(c.executeCode image i fit).1, (c.executeCode image i fit).2,
        image, caller_region_contains_offset _ (c.codeExtent image) i fit⟩, wx⟩
    wx := wx
    scopeAuthority := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩ }

theorem clip_subset {base : Val} (c : Resources base) : Subset (clip c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

end Crypto.BlsG2Mul.Standard.X86_64
