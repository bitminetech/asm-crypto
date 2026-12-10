import Proofs.BlsFp2SignBit.RISCVStandardImages

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (code_frame permission_frame)

def Allowed (scope : BorrowScope) (seen : List (List Access)) : Prop :=
  ∀ e ∈ seen, ∀ access ∈ e, CallAccess scope (memoryEvent access)

structure Placement (base : Addr) (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  reference : Machine
  board : ScalarBoard reference
  ram : ∀ p, scope.protected p → RAMWindow p 1

structure ScheduleState {base : Addr} {scope : BorrowScope} (env : Placement base scope)
    (serial actual : CPU) (machine : Machine) : Prop where
  agrees : BorrowAgreement scope.protected serial actual
  native : StateAgrees machine actual
  system : SystemRegistersAgree env.reference machine
  code : ∀ image : Image, ScheduledCode env.schedule image.bytes (image.address base) actual
  permissions : ScopedPermissions scope serial.mem

set_option maxRecDepth 10000 in
theorem schedule_fragment {base : Addr} {scope : BorrowScope} {env : Placement base scope}
    {serial after actual : CPU} {machine : Machine} (start : ScheduleState env serial actual machine)
    (image : Image) {ops : List Op} {seen : List (List Access)}
    (proof : Replay image.bytes (image.address base) serial ops seen after) (tick : Nat) :
    ∃ final m, OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule tick machine actual seen m final ∧
      ScheduleState env after final m ∧ Allowed scope seen := by
  have permitted := proof.borrowed_accesses start.permissions
  let region := start.code image
  obtain ⟨out, ran, held⟩ := proof.scheduled env.schedule tick start.agrees
    (fun e he a ha => within_scope (permitted e he a ha)) region.held
  have facts := ran.placement region.image region.place region.held region.executable
    (fun e he a ha kind => data_window_of_scope (permitted e he a ha) env.ram kind)
  obtain ⟨m, native, agrees, system⟩ :=
    ran.to_sail facts image.valid image.certificate (env.board.of_system start.system) start.native
  exact ⟨out, m, native,
    ⟨held, agrees, start.system.trans system, fun i => (code_frame ran).keep (start.code i),
      permission_frame proof start.permissions⟩, permitted⟩

inductive LinkedRun (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : LinkedRun base s [] s
  | segment {s t u : CPU} {image : Image} {ops : List Op} {first rest : List (List Access)}
      (part : Replay image.bytes (image.address base) s ops first t) (tail : LinkedRun base t rest u) :
      LinkedRun base s (first ++ rest) u

theorem LinkedRun.append {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (left : LinkedRun base s a t) (right : LinkedRun base t b u) : LinkedRun base s (a ++ b) u := by
  induction left with
  | done => exact right
  | segment first _ ih =>
    rw [List.append_assoc]
    exact .segment first (ih right)

theorem LinkedRun.to_sail {base : Addr} {scope : BorrowScope} {env : Placement base scope}
    {s t actual : CPU} {machine : Machine} {events : List (List Access)}
    (run : LinkedRun base s events t) (start : ScheduleState env s actual machine) (tick : Nat) :
    ∃ out m, OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule tick machine actual events m out ∧
      ScheduleState env t out m ∧ Allowed scope events := by
  induction run generalizing actual machine tick with
  | done => exact ⟨_, _, .nil _ _ _, start, by simp [Allowed]⟩
  | @segment s t u image ops head rest proof tail ih =>
    obtain ⟨mid, next, ran, middle, one⟩ := schedule_fragment start image proof tick
    obtain ⟨out, m, exit, final, two⟩ := ih middle (tick + head.length)
    refine ⟨out, m, ran.append exit, final, ?_⟩
    intro e seen
    rcases List.mem_append.mp seen with h | h
    · exact one _ h
    · exact two _ h

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
