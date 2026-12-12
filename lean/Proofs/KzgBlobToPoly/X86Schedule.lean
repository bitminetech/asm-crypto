import Proofs.KzgBlobToPoly.X86Finish

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict)

def PhysicalInvocation.Environment {base : Val} (c : PhysicalInvocation base) :=
  Crypto.X86_64.Environment (scope base c.cpu c.n)

private theorem schedule_widen {base : Val} {c : PhysicalInvocation base} {env : c.Environment}
    {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule (family base) c.borrowed.authority env tick s events t) :
    LinkedSchedule (family base) c.authority env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetch form observed grants _ ih =>
    refine .step live fetch form observed ⟨?_, ?_⟩ ih
    · intro p h
      exact ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩
    · intro a member p h
      have g := grants.2 a member p h
      refine ⟨g.1, ?_⟩
      cases writes : a.write
      · exact (show c.borrowed.authority.readable p by simpa [writes] using g.2).1
      · exact (show c.borrowed.authority.writable p by simpa [writes] using g.2).1

theorem schedule_path {base : Val} (c : PhysicalInvocation base) (env : c.Environment) {s : Cpu} {events : List Event}
    (run : LinkedReplay (family base) c.borrowed.authority c.cpu events s) :
    ∃ m, LinkedSchedule (family base) c.authority env 0 c.cpu events {s with mem := m} ∧
      KeepsBorrowed (scope base c.cpu c.n) s.mem.read m.read := by
  obtain ⟨out, execution, agree⟩ := run.scheduled env c.borrowed.permissions (fun r j h => .inl (c.image_shared r j h)) 0
    c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at execution
  exact ⟨out, schedule_widen execution, agree⟩

end Crypto.Kzg.BlobToPoly.X86_64
