import Proofs.KzgChallenge.RISCVHashPath
import Proofs.KzgChallenge.RISCVShaSchedule

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem scheduled_hash {image : Image} {base : Addr} {c : Invocation image base}
    {w entry out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op} {events sha : List (List Access)}
    (h : HashPath c w ops events sha entry out)
    (placement : CallerPlacement (hashTarget image base) entry 131200)
    (held : ∀ p, (callBorrow (hashTarget image base) entry 131200).protected p →
      (scope image base c.cpu).protected p)
    (env : MemorySchedule (scope image base c.cpu).protected) (timing : TimingProfile)
    (tick : Nat) (t : CPU) (agree : BorrowAgreement (scope image base c.cpu).protected entry t)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final result, runScheduled env timing tick m t sha.length =
      some (final, result, accessTrace (callCode (message c.blob c.commitment).bytes.size) entry,
        timing.runCost (callCode (message c.blob c.commitment).bytes.size) entry) ∧
      StateAgrees final result ∧ BorrowAgreement (scope image base c.cpu).protected out result ∧
      SystemRegistersAgree m final := by
  obtain ⟨serial, path, perms, _, _⟩ := sha_call_path h.shaEntry
  have exit := path.to_first_return perms (call_has_return (message c.blob c.commitment).bytes.size)
  rw [call_instruction_count] at exit
  have e : runUntilReturn (hashTarget image base) entry (callSteps (message c.blob c.commitment).bytes.size) = some serial := exit
  rw [h.shaReturned] at e
  obtain rfl := Option.some.inj e
  have start : (entry.pc - hashTarget image base).toNat ∈ shaStarts := by
    simpa [h.shaEntry.pc] using sha_entry_boundary
  have code (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      (scope image base c.cpu).protected (hashTarget image base + BitVec.ofNat 64 j) :=
    held _ (.inl (.inr (caller_region_contains_offset (callerImage (hashTarget image base))
      h.shaEntry.imageValid j hj)))
  have foot (a : Access) (ha : a ∈ accessTrace (callCode (message c.blob c.commitment).bytes.size) entry) :
      a.Within (scope image base c.cpu).protected :=
    fun i hi => held _ (call_access_borrow h.shaEntry path a ha i hi)
  obtain ⟨final, result, ran, resultView, resultAgree, system⟩ := run_scheduled_sha path perms
    (call_has_return _) placement.imageWindow h.shaEntry.imageAligned placement.fetchExecutable
    (placement.access_trace h.shaEntry) start env timing code foot tick t agree board view
  have budget := (call_instruction_count (message c.blob c.commitment).bytes.size).trans h.length.symm
  rw [budget] at ran
  exact ⟨final, result, ran, resultView, resultAgree, system⟩

end Crypto.Kzg.Challenge.RISCV64
