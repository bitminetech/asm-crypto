import Proofs.Ed25519Sign.X86Schedule
import Proofs.Ed25519PointMul.X86NativePath

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.SHA512Block.X86_64 (seedDecode)
open Crypto.Ed25519.PointMul.X86_64
  (NativeFetch NativePath textFootprint pointMulImage pointDecode returnImage returnImage_inside addBase doubleBase)

private theorem pointFetch {scope : BorrowScope} {base : Val} {s : Cpu} {i : Instr}
    (held : ∀ p, textFootprint base p → scope.protected p) (decoded : NativeFetch base s i) :
    Nonempty (FetchSite scope s i) := by
  have wrapper (j : Nat) (h : j < byteLength pointMulImage) := held _ (.inl ⟨j, h, rfl⟩)
  have add (j : Nat) (h : j < byteLength Crypto.Ed25519.PointAdd.X86_64.instructions) :=
    held _ (.inr (.inl ⟨j, h, rfl⟩))
  have double (j : Nat) (h : j < byteLength Crypto.Ed25519.PointDouble.X86_64.instructions) :=
    held _ (.inr (.inr (.inl ⟨j, h, rfl⟩)))
  have addField (op : Crypto.Ed25519.PointAdd.Operation) (j : Nat)
      (h : j < byteLength (Crypto.Ed25519.PointAdd.X86_64.childBytes op)) :=
    held _ (.inr (.inr (.inr (.inl ⟨op, j, h, rfl⟩))))
  have doubleField (op : Crypto.Ed25519.PointDouble.Operation) (j : Nat)
      (h : j < byteLength (Crypto.Ed25519.PointDouble.X86_64.childBytes op)) :=
    held _ (.inr (.inr (.inr (.inr ⟨op, j, h, rfl⟩))))
  cases decoded with
  | returning h =>
    exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, returnImage, base + 612#64,
      fun _ within => held _ (.inl (returnImage_inside base within)), h⟩⟩
  | wrapper h => exact ⟨⟨pointDecode, pointMulImage, base, wrapper, h⟩⟩
  | add h =>
    cases h with
    | returning h => exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, _, addBase base, add, h⟩⟩
    | wrapper h => exact ⟨⟨seedDecode, _, addBase base, add, h⟩⟩
    | child op h => exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, _, _, addField op, h⟩⟩
    | add h => exact ⟨⟨Crypto.Ed25519.Add.X86_64.decodeChunk, _, _, addField .add, h⟩⟩
    | sub h => exact ⟨⟨Crypto.X25519.Add.X86_64.decodeChunk, _, _, addField .sub, h⟩⟩
  | double h =>
    cases h with
    | returning h => exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, _, doubleBase base, double, h⟩⟩
    | wrapper h => exact ⟨⟨seedDecode, _, doubleBase base, double, h⟩⟩
    | child op h => exact ⟨⟨Crypto.Poly1305.X86_64.decodeChunk, _, _, doubleField op, h⟩⟩
    | add h => exact ⟨⟨Crypto.Ed25519.Add.X86_64.decodeChunk, _, _, doubleField .add, h⟩⟩
    | sub h => exact ⟨⟨Crypto.X25519.Add.X86_64.decodeChunk, _, _, doubleField .sub, h⟩⟩

theorem Replay.ofPointMul {scope base auth before after events}
    (path : NativePath base auth before events after)
    (rights : ScopedAuthority scope auth)
    (held : ∀ p, textFootprint base p → scope.protected p) :
    Replay scope before events after := by
  induction path with
  | nil => exact .nil _
  | @step s out i data rest live fetched form grants _ ih =>
    have safe : SafeEffect s i data := by
      refine ⟨?_, fun m => form.memory m live⟩
      cases form with
      | standard f _ => exact f.platform _ live
      | seed f _ => exact f.platform _ live
      | control _ _ _ frame => exact frame
    have access : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a seen p h => (grants.2 a seen p h).2)
    obtain ⟨site⟩ := pointFetch held fetched
    exact .step site live safe access ih

#print axioms Replay.ofPointMul

end Crypto.Ed25519.Sign.X86_64
