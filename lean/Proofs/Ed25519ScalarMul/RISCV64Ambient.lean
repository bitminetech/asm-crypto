import Proofs.Ed25519ScalarMul.RISCV64AmbientResult
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.Ed25519.ScalarMul.RISCV64.Standard

variable [layout : ModulusLayout]

open Crypto.Ed25519.ScalarMul.RISCV64
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_scope)

open Crypto.Baseline
open Crypto.Ed25519.ScalarMulImage.RISCV64 (instructions)
open Crypto.P256.ModMul.RISCV64 (initialRegisters)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (SailTransfer within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (Op CodeGrants Replay ScheduledExecution execute observations fragment_replay)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 12000 in
private theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.cpu program events (execute program c.cpu) ∧
      ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧ Result c out ∧
      ∀ step ∈ events, ∀ a ∈ step, CallAccess (scope base c.cpu) (memoryEvent a) := by
  have runnable : c.cpu.mem.canExec base (byteLength instructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.executable j (by
      change j < byteLength instructions + 2
      omega)
  have entry : CodeGrants instructions base c.cpu := ⟨c.codeAlign, runnable⟩
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, replay⟩ := fragment_replay image_checked pc c.code entry (nativeGrants c.cpu c.data)
  let small := clipped c
  have smallRunnable : small.cpu.mem.canExec base (byteLength instructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp small.executable j (by
      change j < byteLength instructions + 2; omega)
  have smallEntry : CodeGrants instructions base small.cpu := ⟨small.codeAlign, smallRunnable⟩
  have smallPc : small.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using small.pc
  obtain ⟨smallEvents, smallReplay⟩ := fragment_replay image_checked smallPc small.code smallEntry (nativeGrants small.cpu small.data)
  have smallScope : scope base small.cpu = scope base c.cpu := by
    simp [small, clipped, scope, modulusRegion, Crypto.P256.ModMul.RISCV64.stackRegion,
      Crypto.P256.ModMul.RISCV64.resultRegion, Crypto.P256.ModMul.RISCV64.leftRegion,
      Crypto.P256.ModMul.RISCV64.rightRegion, Crypto.P256.ModMul.RISCV64.constantRegion,
      Crypto.P256.ModMul.RISCV64.savedStack, reorder_effect, view_register]
  have rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions (scope base small.cpu) small.cpu.mem := by
    rw [smallScope]
    simpa [small, clipped, view_mem] using restricted_scope (scope base c.cpu) c.cpu.mem
  have held := smallReplay.borrowed_accesses rights
  have same : Crypto.Poly1305.RISCV64.PublicFlow initialRegisters small.cpu c.cpu := by
    exact ⟨rfl, fun r hr => view_register _ _ _⟩
  have trace := smallReplay.observations_eq.trans ((public_trace same).trans replay.observations_eq.symm)
  have allowed : ∀ step ∈ events, ∀ a ∈ step, CallAccess (scope base c.cpu) (memoryEvent a) := by
    rw [← trace]
    simpa only [smallScope] using held
  obtain ⟨out, native, agreement⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun step found a present => within_scope (allowed step found a present))
    (fun j fits => c.code_borrowed j (by change _ < byteLength instructions + 2; omega))
  exact ⟨out, events, replay, native, result_from_agreement c replay agreement, allowed⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => program.length
  scheduled := fun {base} c env events out => ScheduledExecution instructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧ cost = events.length
  samePublic a b := Crypto.Poly1305.RISCV64.PublicFlow initialRegisters a.cpu b.cpu

private theorem access_record {base : Addr} (c : Invocation base) {events : List (List Access)}
    (allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  intro e yes a mem
  obtain ⟨access, seen, rfl⟩ := List.mem_map.mp mem
  exact allowed e yes access seen

def symbolicRequirements := specification.requirements

theorem symbolic_equal : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, replay, run, result, allowed⟩ := scheduled c env
    exact ⟨out, events, run, replay.event_count.le, result, access_record c allowed⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, replayA, nativeA, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, replayB, nativeB, _, _⟩ := scheduled b envB
    have trace : eventsA = eventsB := replayA.observations_eq.trans ((public_trace same).trans replayB.observations_eq.symm)
    rw [← trace] at nativeB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ChunkCodePlacement instructions base c.cpu.mem
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

private theorem SailEnvironment.executable {base : Addr} {c : Invocation base}
    (env : SailEnvironment c) (tick : Nat) (cpu : CPU)
    (before : cpu.mem.canExec base (byteLength instructions + 2) = true) :
    (env.legacy.schedule.advance tick cpu).canExec base (byteLength instructions + 2) = true := by
  have cells (j : Nat) (within : j < byteLength instructions + 2) :=
    env.legacy.schedule.preserves tick cpu _ (c.code_borrowed j within)
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ cells).symm.trans before

def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {c} env events out machine =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events machine out ∧ StateAgrees machine out ∧ SystemRegistersAgree env.machine machine
  realize := by
    intro base c env events out native
    obtain ⟨_, _, _, serial, _, allowed⟩ := scheduled c env.legacy
    have observed := ScheduledExecution.events_eq native serial
    have place := ScheduledExecution.placement native c.code env.placement
      (fun j fit => c.code_borrowed j (by change _ < byteLength instructions + 2; omega))
      env.executable (by
        intro step member a belongs kind
        exact data_window_of_scope (allowed step (observed ▸ member) a belongs) env.ram kind)
    exact ScheduledExecution.to_sail native place operand_forms
      (fun m i profile within => sail_certificate m i profile within) env.board env.initial

end Crypto.Ed25519.ScalarMul.RISCV64.Standard

namespace Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul

def requirements : Crypto.Baseline.Stateless.Requirements := Standard.sailTransfer.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Standard.sailTransfer.equal Standard.symbolic_equal (fun _ => ()) (fun checked => checked.1)

#print axioms equal

end Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul
