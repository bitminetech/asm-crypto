import Proofs.Secp256k1Decompress.X86Outcome

namespace Crypto.Secp256k1.Decompress.X86_64
open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 23000
set_option maxHeartbeats 240000

attribute [local irreducible] agrees


open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (read8_of_cell)

private theorem as_cell {m n : Mem} {p : Val} (h : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by
  simp only [byteView,Arm64.Memory.ofFn,h]

theorem realize {base : Val} (c : Call base) (env : c.Environment)
    {u ideal : Cpu} {events : List Event} (path : LinkedReplay (family base) c.authority c.cpu events ideal)
    (d : Result base c.cpu u) (r : Returned c.cpu u ideal) :
    ∃ actual, LinkedSchedule (family base) c.authority env 0 c.cpu events actual ∧ Outcome c actual ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem,run,agreement⟩ := path.scheduled env c.permissions (code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at run
  have equal (p) (h : (borrowScope base c.cpu).protected p) : mem.read p = u.mem.read p :=
    (agreement p h).trans (by rw [r.memory])
  refine ⟨_,run,⟨?_,r.stack,r.pc,r.restored,r.live,path.keeps_platform,?_⟩,path.borrowed_accesses c.permissions⟩
  · exact d.value.transfer r.status c.invocation.output.extent
      (fun p h => as_cell (equal p (.inr (.inr h))))
  · intro p held ex
    exact (equal p held).trans (read8_of_cell p (d.unchanged p (fun h => ex (.inl h)) (fun h => ex (.inr h))))

end Crypto.Secp256k1.Decompress.X86_64
