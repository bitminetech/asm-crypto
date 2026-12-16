import Proofs.KzgComputeChallenge.RISCVHashSha
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_exec view_mem)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem cost_same (code : List Instruction) (s t : CPU) :
    unitTiming.runCost code s = unitTiming.runCost code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons i rest ih =>
    rw [TimingProfile.runCost, TimingProfile.runCost,ih (i.step s) (i.step t)]
    rfl

theorem outer_sha {image : Image} {base : Addr} {c : FullInvocation image base}
    {w entry out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op} {events sha : List (List Access)}
    (h : HashPath c.toInvocation w ops events sha entry out)
    (place : c.Placement) {outer : BorrowScope} (wide : Delegated outer (scope image base c.cpu))
    (env : MemorySchedule outer.protected) (tick : Nat)
    (serial t : CPU) (seen : entry = view (scope image base c.cpu) serial)
    (agree : BorrowAgreement outer.protected serial t)
    {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m t) :
    ∃ restored final result, runScheduled env unitTiming tick m t sha.length =
      some (final, result, accessTrace (callCode (message c.blob c.commitment).bytes.size) entry,
        unitTiming.runCost (callCode (message c.blob c.commitment).bytes.size) entry) ∧
      StateAgrees final result ∧ BorrowAgreement outer.protected restored result ∧ SystemRegistersAgree m final ∧
      out = view (scope image base c.cpu) restored ∧
      ∀ p, ¬(scope image base c.cpu).exclusive p → restored.mem.cells p = serial.mem.cells p := by
  obtain ⟨placement,held⟩ := sha_placement h place
  obtain ⟨small, path, perms, _, _⟩ := sha_call_path h.shaEntry
  have exit := path.to_first_return perms (call_has_return (message c.blob c.commitment).bytes.size)
  rw [call_instruction_count] at exit
  have e : runUntilReturn (hashTarget image base) entry (callSteps (message c.blob c.commitment).bytes.size) = some small := exit
  rw [h.shaReturned] at e
  obtain rfl := Option.some.inj e
  obtain ⟨restored,serialPath,serialPerm,projected,off,trace,access⟩ := restore_sha path perms serial seen
  have start : (serial.pc - hashTarget image base).toNat ∈ shaStarts := by
    have pc := h.shaEntry.pc
    rw [seen,Crypto.BlsFp6Mul.RISCV64.view_pc] at pc
    simpa [pc] using sha_entry_boundary
  have code (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      (scope image base c.cpu).protected (hashTarget image base + BitVec.ofNat 64 j) :=
    held _ (.inl (.inr (caller_region_contains_offset (callerImage (hashTarget image base))
      h.shaEntry.imageValid j hj)))
  have exec := placement.fetchExecutable
  rw [seen,view_mem,restricted_exec (fun i hi => code i (Nat.lt_of_lt_of_le hi
    (by decide +kernel : codeEnd + 2 ≤ Crypto.RISCV64.image.size)))] at exec
  obtain ⟨final, result, ran, resultView, resultAgree, system⟩ := run_scheduled_sha serialPath serialPerm
    (call_has_return _) placement.imageWindow h.shaEntry.imageAligned exec
    (by rw [← trace]; exact placement.access_trace h.shaEntry) start env unitTiming
    (fun i hi => wide.protects _ (code i hi)) (fun a hit => within_scope (wide.widen (access a hit)))
    tick t agree board initial
  have budget := (call_instruction_count (message c.blob c.commitment).bytes.size).trans h.length.symm
  rw [budget,← trace,cost_same _ serial entry] at ran
  exact ⟨restored,final,result,ran,resultView,resultAgree,system,projected,off⟩

#print axioms outer_sha
end Crypto.Kzg.Challenge.RISCV64
