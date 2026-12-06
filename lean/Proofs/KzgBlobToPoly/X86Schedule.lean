import Proofs.KzgBlobToPoly.X86Finish

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu c.n)

theorem protect_image {base : Val} (c : Invocation base) (image : Image) (i : Nat)
    (inside : i < byteLength image.bytes) :
    (scope base c.cpu c.n).protected (image.address base + BitVec.ofNat 64 i) := by
  let region : Region := ⟨image.address base, byteLength image.bytes⟩
  have listed : region ∈ fixedRegions base c.cpu := by
    cases image with
    | wrapper => simp [region, fixedRegions, codeArea, Image.address, Image.bytes]
    | child tag =>
      cases tag with
      | wrapper =>
        change Child.codeRegion (parserBase base) ∈ fixedRegions base c.cpu
        simp [fixedRegions]
      | callee =>
        change Child.multiplyCodeRegion (parserBase base) ∈ fixedRegions base c.cpu
        simp [fixedRegions]
  exact .inl (.inr ⟨region, listed, caller_region_contains_offset _ (c.fixedValid _ listed) _ inside⟩)

theorem schedule_path {base : Val} (c : Invocation base) (env : c.Environment) {s : Cpu} {events : List Event}
    (run : LinkedReplay (family base) c.authority c.cpu events s) :
    ∃ m, LinkedSchedule (family base) c.authority env 0 c.cpu events {s with mem := m} ∧
      KeepsBorrowed (scope base c.cpu c.n) s.mem.read m.read := by
  obtain ⟨out, execution, agree⟩ := run.scheduled env c.permissions (protect_image c) 0
    c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at execution
  exact ⟨out, execution, agree⟩

end Crypto.Kzg.BlobToPoly.X86_64
