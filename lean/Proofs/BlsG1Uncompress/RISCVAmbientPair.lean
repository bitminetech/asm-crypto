import Proofs.BlsG1Uncompress.RISCVRejectView
import Proofs.BlsG1Uncompress.RISCVFixedRegisters

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_register view_mem)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem scheduled_register {sc : BorrowScope} {P : Addr → Prop} {proofOut serial actual : CPU}
    (shown : proofOut = view sc serial) (agreement : BorrowAgreement P serial actual)
    (r : Crypto.RISCV64.Reg) : proofOut.reg r = actual.reg r := by
  rw [shown, view_register]
  simp only [Crypto.RISCV64.CPU.reg, agreement.registers]

theorem scheduled_abi {sc : BorrowScope} {P : Addr → Prop} {s proofOut serial actual : CPU}
    (shown : proofOut = view sc serial) (agreement : BorrowAgreement P serial actual)
    (abi : SerialABI s proofOut) : SerialABI s actual :=
  abi.same_control (shown ▸ (view_pc sc serial).trans agreement.pc) (scheduled_register shown agreement)

theorem result_across_schedule {base : Addr} {s proofOut serial actual : CPU} (h : CallerMemory s)
    (result : SerialResult s proofOut) (shown : proofOut = view (scope base s) serial)
    (agreement : BorrowAgreement (scope base s).protected serial actual) :
    SerialResult s actual := by
  have reg := scheduled_register shown agreement
  have word (off : Nat) (fits : off + 48 ≤ 144) :
      readWords proofOut.mem (outputField s off).base = readWords actual.mem (outputField s off).base := by
    apply Crypto.BlsFp12Conjugate.words_agree _ _ (output_field_valid h off fits)
    intro p contains
    have held : (scope base s).exclusive p := Or.inr (output_field_subset h off fits p contains)
    rw [shown, view_mem, sqrt_restricted_cell_exclusive _ _ p held]
    exact agreement.memory p (Or.inr held)
  have x : readWords proofOut.mem (s.reg 11#5) = readWords actual.mem (s.reg 11#5) := by
    simpa only [outputField, BitVec.add_zero] using word 0 (by decide)
  refine ⟨(reg _).symm.trans result.status, (reg _).symm.trans result.stack, ?_⟩
  intro point ref
  have coords := result.coordinates point ref
  unfold readPoint at coords ⊢
  have y : readWords proofOut.mem (s.reg 11#5 + 48#64) = readWords actual.mem (s.reg 11#5 + 48#64) :=
    word 48 (by decide)
  have z : readWords proofOut.mem (s.reg 11#5 + 96#64) = readWords actual.mem (s.reg 11#5 + 96#64) :=
    word 96 (by decide)
  rw [← x, ← y, ← z]
  exact coords

structure SailResult (base : Addr) (s : CPU) (env : MemorySchedule (scope base s).protected)
    (tick : Nat) (m : Machine) (events : List (List Access)) (n : Machine) (out : CPU) : Prop where
  replay : SailReplay env tick m s events n out
  final : StateAgrees n out
  system : SystemRegistersAgree m n
  result : SerialResult s out
  abi : SerialABI s out
  fixed : ∀ r, Fixed r → out.reg r = s.reg r
  readonly : ∀ p, (scope base s).protected p → ¬ (scope base s).exclusive p →
    out.mem.cells p = s.mem.cells p
  rollback : Crypto.BlsG1Uncompress.reference (callerBytes s) = none →
    ∀ p, (callerOutput s).Contains p → out.mem.cells p = s.mem.cells p
  owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)

theorem retire_serial_result {base : Addr} {s proofOut : CPU} (memory : CallerMemory s)
    (image : CallerImage base s) (ram : ∀ p, (scope base s).protected p → RAMWindow p 1)
    (env : MemorySchedule (scope base s).protected) (tick : Nat) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m s)
    {events : List (List Access)} (run : LinkedRun base (proofView base s) events proofOut)
    (result : SerialResult s proofOut) (abi : SerialABI s proofOut)
    (accepted : Crypto.BlsG1Uncompress.reference (callerBytes s) ≠ none) :
    ∃ n out, SailResult base s env tick m events n out := by
  obtain ⟨n, out, serial, path, final, system, same, viewEq, serialPath, readonly, owned⟩ :=
    run.retire_view (env := env) (caller_images image) (caller_sail_placement image ram) tick board start
  exact ⟨n, out, path, final, system, result_across_schedule memory result viewEq same, scheduled_abi viewEq same abi,
    fun r fixed => (scheduled_register viewEq same r).symm.trans
      ((viewEq ▸ view_register (scope base s) serial r).trans (serialPath.fixed_register (caller_images image) r fixed)),
    fun p held shared => (same.memory p held).symm.trans (readonly p shared),
    fun bad => False.elim (accepted bad), owned⟩

theorem retire_reject_result {base : Addr} {s proofOut : CPU} (memory : CallerMemory s)
    (image : CallerImage base s) (ram : ∀ p, (scope base s).protected p → RAMWindow p 1)
    (env : MemorySchedule (scope base s).protected) (tick : Nat) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m s)
    {events : List (List Access)} (run : LinkedRun base (rejectView base s) events proofOut)
    (result : SerialResult s proofOut) (abi : SerialABI s proofOut)
    (bad : Crypto.BlsG1Uncompress.reference (callerBytes s) = none) :
    ∃ n out, SailResult base s env tick m events n out := by
  have narrow := run.borrowed (Crypto.BlsFp6Mul.RISCV64.restricted_scope (rejectScope base s) s.mem)
  have owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a) := by
    intro e he a ha
    obtain ⟨read, write, release, changePerm⟩ := narrow e he a ha
    exact ⟨fun p hit => reject_scope_protected.mp (read p hit),
      fun p hit => reject_scope_exclusive (write p hit), release, changePerm⟩
  obtain ⟨serial, serialPath, shown, frame⟩ := run.restore (rejectScope base s) s rfl
  obtain ⟨n, out, replay, final, stable, agree⟩ :=
    serialPath.retire (env := env) (caller_images image) (caller_sail_placement image ram) owned tick
      (BorrowAgreement.refl _ _) board start
  have reg := scheduled_register shown agree
  have serialResult : SerialResult s out :=
    ⟨(reg _).symm.trans result.status, (reg _).symm.trans result.stack,
      fun _ impossible => by
        have contradiction := bad.symm.trans impossible
        cases contradiction⟩
  have keep (p : Addr) (held : (scope base s).protected p) (outside : ¬(rejectScope base s).exclusive p) :
      out.mem.cells p = s.mem.cells p :=
    (agree.memory p held).symm.trans (frame p outside)
  exact ⟨n, out, replay, final, stable, serialResult, scheduled_abi shown agree abi,
    fun r fixed => (reg r).symm.trans
      ((shown ▸ view_register (rejectScope base s) serial r).trans (serialPath.fixed_register (caller_images image) r fixed)),
    fun p held outside => keep p held (fun stack => outside (Or.inl stack)),
    fun _ p hit => keep p (Or.inr (Or.inr hit)) (fun stack => memory.stackOutput p ⟨stack, hit⟩), owned⟩

/-- Both caller states retire the same wrapper and linked child events on the Sail model. -/
theorem ambient_paired {base : Addr} {s t : CPU} (pcS : s.pc = base) (pcT : t.pc = base)
    (same : SamePublic s t) (memoryS : CallerMemory s) (memoryT : CallerMemory t)
    (imageS : CallerImage base s) (imageT : CallerImage base t)
    (ramS : ∀ p, (scope base s).protected p → RAMWindow p 1)
    (ramT : ∀ p, (scope base t).protected p → RAMWindow p 1)
    (envS : MemorySchedule (scope base s).protected) (envT : MemorySchedule (scope base t).protected)
    (writableS : OutputWritable s) (writableT : OutputWritable t)
    (tick : Nat) {mS mT : Machine} (boardS : ScalarBoard mS) (boardT : ScalarBoard mT)
    (startS : StateAgrees mS s) (startT : StateAgrees mT t) :
    ∃ events nS nT outS outT, events.length ≤ instructionBound ∧ SailResult base s envS tick mS events nS outS ∧
      SailResult base t envT tick mT events nT outT := by
  have sameRef := congrArg Crypto.BlsG1Uncompress.reference same.bytes
  by_cases bad : Crypto.BlsG1Uncompress.reference (callerBytes s) = none
  · obtain ⟨events, left, right, count, runS, runT, resS, resT, abiS, abiT⟩ :=
      serial_reject_pair pcS pcT same memoryS memoryT imageS imageT ramS ramT bad
    obtain ⟨nS, outS, left⟩ := retire_reject_result memoryS imageS ramS envS tick boardS startS runS resS abiS bad
    obtain ⟨nT, outT, right⟩ := retire_reject_result memoryT imageT ramT envT tick boardT startT runT resT abiT (sameRef.symm.trans bad)
    exact ⟨events, nS, nT, outS, outT, count, left, right⟩
  · obtain ⟨events, left, right, count, runS, runT, resS, resT, abiS, abiT⟩ :=
      serial_paired pcS pcT same memoryS memoryT imageS imageT ramS ramT (fun _ => writableS) (fun _ => writableT)
    obtain ⟨nS, outS, left⟩ := retire_serial_result memoryS imageS ramS envS tick boardS startS runS resS abiS bad
    obtain ⟨nT, outT, right⟩ := retire_serial_result memoryT imageT ramT envT tick boardT startT runT resT abiT (fun h => bad (sameRef.trans h))
    exact ⟨events, nS, nT, outS, outT, count, left, right⟩

end Crypto.BlsG1Uncompress.RISCV64
