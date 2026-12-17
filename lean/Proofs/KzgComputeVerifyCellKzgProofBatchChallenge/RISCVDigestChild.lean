import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestImage
import Proofs.KzgComputeChallenge.RISCVHashSha
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

namespace Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.Challenge.RISCV64 (restore_sha outer_segment restore_replay)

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
    {w entry out : CPU} {events sha : List (List Access)}
    (h : NativeHashLinked c.toInvocation w entry out events sha)
    (frame : SharedFrame c entry)
    (place : c.Placement) {outer : BorrowScope} (wide : Delegated outer (c.toInvocation.scope))
    (env : MemorySchedule outer.protected) (tick : Nat)
    (serial t : CPU) (seen : entry = view (c.toInvocation.scope) serial)
    (agree : BorrowAgreement outer.protected serial t)
    {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m t) :
    ∃ restored final result, runScheduled env unitTiming tick m t sha.length =
      some (final, result, accessTrace (callCode c.args.sha.bytes.size) entry,
        unitTiming.runCost (callCode c.args.sha.bytes.size) entry) ∧
      StateAgrees final result ∧ BorrowAgreement outer.protected restored result ∧ SystemRegistersAgree m final ∧
      out = view (c.toInvocation.scope) restored ∧
      ∀ p, ¬(c.toInvocation.scope).exclusive p → restored.mem.cells p = serial.mem.cells p := by
  obtain ⟨placement,held⟩ := sha_placement h place frame
  obtain ⟨small, path, perms, _, _⟩ := sha_call_path h.entry
  have exit := path.to_first_return perms (call_has_return c.args.sha.bytes.size)
  rw [call_instruction_count] at exit
  have e : runUntilReturn (shaBase image base) entry (callSteps c.args.sha.bytes.size) = some small := exit
  rw [h.nativeReturn] at e
  obtain rfl := Option.some.inj e
  obtain ⟨restored,serialPath,serialPerm,projected,off,trace,access⟩ := restore_sha path perms serial seen
  have start : (serial.pc - shaBase image base).toNat ∈ shaStarts := by
    have pc := h.entry.pc
    rw [seen,Crypto.BlsFp6Mul.RISCV64.view_pc] at pc
    simpa [pc] using sha_entry_boundary
  have code (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      (c.toInvocation.scope).protected (shaBase image base + BitVec.ofNat 64 j) :=
    held _ (.inl (.inr (caller_region_contains_offset (callerImage (shaBase image base))
      h.entry.imageValid j hj)))
  have exec := placement.fetchExecutable
  rw [seen,view_mem,restricted_exec (fun i hi => code i (Nat.lt_of_lt_of_le hi
    (by decide +kernel : codeEnd + 2 ≤ Crypto.RISCV64.image.size)))] at exec
  obtain ⟨final, result, ran, resultView, resultAgree, system⟩ := run_scheduled_sha serialPath serialPerm
    (call_has_return _) placement.imageWindow h.entry.imageAligned exec
    (by rw [← trace]; exact placement.access_trace h.entry) start env unitTiming
    (fun i hi => wide.protects _ (code i hi)) (fun a hit => within_scope (wide.widen (access a hit)))
    tick t agree board initial
  have budget := (call_instruction_count c.args.sha.bytes.size).trans h.length.symm
  rw [budget,← trace,cost_same _ serial entry] at ran
  exact ⟨restored,final,result,ran,resultView,resultAgree,system,projected,off⟩

#print axioms outer_sha




open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay loaded)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_exec view_mem)
open Crypto.Kzg.ComputeChallenge (Delegated)

theorem wide_fragment {image : Image} {base : Addr} {c : FullInvocation image base}
    (geo : c.Placement) {outer : BorrowScope} (wide : Delegated outer (c.toInvocation.scope))
    (env : MemorySchedule outer.protected) (ram : ∀ p, outer.protected p → RAMWindow p 1)
    (i : Code) {s t out : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (path : Replay (i.bytes image) (i.address image base) s ops events out)
    (frame : SharedFrame c s) (tick : Nat) (orig : CPU) (seen : s = view (c.toInvocation.scope) orig)
    (agree : BorrowAgreement outer.protected orig t)
    {m : Machine} (board : ScalarBoard m) (initial : StateAgrees m t) :
    ∃ restored final actual, ScalarRun env tick m t events final actual ∧ StateAgrees final actual ∧
      SystemRegistersAgree m final ∧ BorrowAgreement outer.protected restored actual ∧
      out = view (c.toInvocation.scope) restored ∧
      ∀ p, ¬(c.toInvocation.scope).exclusive p → restored.mem.cells p = orig.mem.cells p := by
  obtain ⟨code, place⟩ := placed_code geo frame i
  have held := c.held_image i
  obtain ⟨restored,serial,projected,off⟩ := restore_replay path orig seen
  have permission := path.borrowed_accesses (c.permissions.preserved frame.permissions)
  have grants := fun e he a ha => wide.widen (permission e he a ha)
  have code' : loaded (i.bytes image) (i.address image base) orig := by
    intro j hj
    rw [seen] at code
    exact (congrArg UInt8.ofBitVec (restricted_read8 (c.toInvocation.scope) orig.mem _).symm).trans (code j hj)
  have place' : ChunkCodePlacement (i.bytes image) (i.address image base) orig.mem := by
    have exec := place.executable
    rw [seen,view_mem,restricted_exec held] at exec
    exact ⟨place.window,exec,place.packed⟩
  have lifted := fun j hj => wide.protects _ (held j hj)
  have segment :
      ∃ final actual, ScalarRun env tick m t events final actual ∧ StateAgrees final actual ∧
        SystemRegistersAgree m final ∧ BorrowAgreement outer.protected restored actual := by
    have window : ∀ p, outer.protected p → RAMWindow p 1 := by
      exact ram
    cases i
    · exact outer_segment serial _ grants env tick agree code' place' lifted window
        (wrapper_valid image) (sail_certificate image) board initial
    · exact outer_segment serial _ grants env tick agree code' place' lifted window
        Crypto.Kzg.FrFromDigest.RISCV64.wrapper_valid Crypto.Kzg.FrFromDigest.RISCV64.sail_certificate board initial
    · exact outer_segment serial _ grants env tick agree code' place' lifted window
        Crypto.Kzg.FrMul.RISCV64.operand_forms Crypto.Kzg.FrMul.RISCV64.sail_certificate board initial
  obtain ⟨final,actual,run,state,system,cells⟩ := segment
  exact ⟨restored,final,actual,run,state,system,cells,projected,off⟩

#print axioms wide_fragment

end Crypto.Kzg.CellChallenge.RISCV64
