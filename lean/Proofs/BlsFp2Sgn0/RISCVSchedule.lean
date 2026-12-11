import Proofs.BlsFp2Sgn0.RISCVResources

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (code_frame permission_frame)

def Allowed (scope : BorrowScope) (seen : List (List Access)) : Prop :=
  ∀ e ∈ seen, ∀ access ∈ e, CallAccess scope (memoryEvent access)

structure ScheduleState {base : Addr} {c : AmbientInvocation base} (env : c.Environment)
    (serial actual : CPU) (machine : Machine) : Prop where
  agrees : BorrowAgreement (scope base c.cpu).protected serial actual
  native : StateAgrees machine actual
  system : SystemRegistersAgree env.reference machine
  code : ∀ image : Image, ScheduledCode env.schedule image.bytes (image.address base) actual

def AmbientInvocation.Environment.start {base : Addr} {c : AmbientInvocation base} (env : c.Environment) :
    ScheduleState env c.cpu c.cpu env.reference where
  agrees := BorrowAgreement.refl _ _
  native := env.initial
  system := fun _ _ => rfl
  code r := ⟨c.images r, env.placement r, fun off inside => .inl (.inl ⟨r, Crypto.ARM64.Imported.caller_region_contains_offset _ (c.imageValid r) off (by change off < byteLength r.bytes + 2; omega)⟩), env.countValid r⟩

set_option maxRecDepth 10000 in
theorem schedule_fragment {base : Addr} {c : AmbientInvocation base} {env : c.Environment}
    {serial after actual : CPU} {machine : Machine} (start : ScheduleState env serial actual machine)
    (image : Image) (poly : image.poly) {ops : List Op} {seen : List (List Access)}
    (proof : Replay image.bytes (image.address base) serial ops seen after) (tick : Nat)
    (permitted : Allowed (scope base c.cpu) seen) :
    ∃ final m, SailRun env.schedule tick machine actual seen m final ∧
      ScheduleState env after final m := by
  let region := start.code image
  obtain ⟨out, ran, held⟩ := proof.scheduled env.schedule tick start.agrees
    (fun e he a ha => within_scope (permitted e he a ha)) region.held
  have facts := ran.placement region.image region.place region.held region.executable
    (fun e he a ha kind => data_window_of_scope (permitted e he a ha) env.ram kind)
  obtain ⟨m, native, agrees, system⟩ :=
    ran.to_sail facts (image.valid poly) (image.certificate poly) (env.board.of_system start.system) start.native
  exact ⟨out, m, extend_schedule native,
    ⟨held, agrees, start.system.trans system, fun i => (code_frame ran).keep (start.code i)⟩⟩

end Crypto.BlsFp2Sgn0.RISCV64
