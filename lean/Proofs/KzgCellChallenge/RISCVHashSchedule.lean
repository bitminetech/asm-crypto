import Proofs.KzgCellChallenge.RISCVCodePlacement
import Proofs.KzgChallenge.RISCVShaSchedule

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem scheduled_hash {image : Image} {base : Addr} {c : Invocation image base}
    {w entry out : CPU} {events sha : List (List Access)}
    (h : NativeHashLinked c w entry out events sha)
    (placement : CallerPlacement (shaBase image base) entry (c.args.input 0).bytes)
    (held : ∀ p, (callBorrow (shaBase image base) entry (c.args.input 0).bytes).protected p →
      c.scope.protected p)
    (env : MemorySchedule c.scope.protected) (timing : TimingProfile)
    (tick : Nat) (t : CPU) (agree : BorrowAgreement c.scope.protected entry t)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final result, runScheduled env timing tick m t sha.length =
      some (final, result, accessTrace (callCode c.args.sha.bytes.size) entry,
        timing.runCost (callCode c.args.sha.bytes.size) entry) ∧
      StateAgrees final result ∧ BorrowAgreement c.scope.protected out result ∧
      SystemRegistersAgree m final := by
  obtain ⟨serial, path, perms, _, _⟩ := sha_call_path h.entry
  have exit := path.to_first_return perms (call_has_return c.args.sha.bytes.size)
  rw [call_instruction_count] at exit
  have e : runUntilReturn (shaBase image base) entry (callSteps c.args.sha.bytes.size) = some serial := exit
  rw [h.nativeReturn] at e
  obtain rfl := Option.some.inj e
  have start : (entry.pc - shaBase image base).toNat ∈ shaStarts := by
    simpa [h.entry.pc] using sha_entry_boundary
  have code (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      c.scope.protected (shaBase image base + BitVec.ofNat 64 j) :=
    held _ (.inl (.inr (caller_region_contains_offset (callerImage (shaBase image base))
      h.entry.imageValid j hj)))
  have foot (a : Access) (ha : a ∈ accessTrace (callCode c.args.sha.bytes.size) entry) :
      a.Within c.scope.protected :=
    fun i hi => held _ (call_access_borrow h.entry path a ha i hi)
  obtain ⟨final, result, ran, resultView, resultAgree, system⟩ := run_scheduled_sha path perms
    (call_has_return _) placement.imageWindow h.entry.imageAligned placement.fetchExecutable
    (placement.access_trace h.entry) start env timing code foot tick t agree board view
  have budget := (call_instruction_count c.args.sha.bytes.size).trans h.length.symm
  rw [budget] at ran
  exact ⟨final, result, ran, resultView, resultAgree, system⟩

end Crypto.Kzg.CellChallenge.RISCV64
