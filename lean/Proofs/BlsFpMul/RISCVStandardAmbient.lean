import Proofs.BlsFpMul.RISCVStandardResult
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFpMul.RISCV64.StandardCall.Ambient

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (SailTransfer within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (Op CodeGrants Replay ScheduledExecution execute observations fragment_replay)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort


open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_read64 restricted_exec restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFpMul.RISCV64 (readLimbs poolAddress)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    code := ?_
    codeValid := c.codeValid
    codeAlign := c.codeAlign
    regions := ?_
    separated := c.separated
    executable := ?_
    stackAlign := c.stackAlign
    linkAlign := c.linkAlign
    leftAlign := c.leftAlign
    rightAlign := c.rightAlign
    resultAlign := c.resultAlign
    constantsAlign := c.constantsAlign
    permissions := ?_
    leftRead := ?_
    rightRead := ?_
    constantsRead := ?_
    resultWrite := ?_
    stackRead := ?_
    stackWrite := ?_
    constants := ?_
    inverse := ?_
    rightBound := ?_ }
  · intro i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.code i hi
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (fun j hi => c.code_borrowed j hi)]
    exact c.executable
  · exact ⟨c.regions.stack, c.regions.result, c.regions.left, c.regions.right, c.regions.constants,
      c.regions.resultSeparate, c.regions.leftSeparate, c.regions.rightSeparate, c.regions.constantsSeparate,
      c.regions.leftDisjoint, c.regions.rightDisjoint⟩
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inl hp, fun h => c.regions.leftDisjoint p ⟨h, hp⟩⟩))) (c.leftRead p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inr hp, fun h => c.regions.rightDisjoint p ⟨h, hp⟩⟩))) (c.rightRead p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl hp))) (c.constantsRead p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (.inl hp) (c.resultWrite p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inr (.inr hp)) (c.stackRead p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (.inr hp) (c.stackWrite p hp)
  · simpa only [view_mem, readLimbs, restricted_read64] using c.constants
  · simpa only [view_mem, restricted_read64] using c.inverse
  · simpa only [view_mem, readLimbs, restricted_read64] using c.rightBound
  · rw [view_mem]
    exact restricted_scope sc c.cpu.mem

structure Environment {base : Addr} (call : Call base) where
  schedule : Crypto.RISCV64.MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base call.cpu) (event tick state)

private theorem path {base : Addr} (c : Call base) :
    ∃ events, Replay Standard.riscvInstructions base c.cpu stagedCode events (execute stagedCode c.cpu) := by
  have runnable : c.cpu.mem.canExec base (byteLength Standard.riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.executable j (by
      change j < byteLength Standard.riscvInstructions + 2
      omega)
  have entry : CodeGrants Standard.riscvInstructions base c.cpu := ⟨c.codeAlign, runnable⟩
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay (ops := stagedCode) image_checked pc c.code entry (call_grants c.cpu c.data)

private theorem scheduled {base : Addr} (c : Call base) (env : Environment c) :
    ∃ out events, Replay Standard.riscvInstructions base c.cpu stagedCode events (execute stagedCode c.cpu) ∧
      ScheduledExecution Standard.riscvInstructions base env.schedule 0 c.cpu stagedCode events out ∧ CallResult c out ∧
      ∀ step ∈ events, ∀ a ∈ step, CallAccess (scope base c.cpu) (memoryEvent a) := by
  obtain ⟨events, replay⟩ := path c
  let small := clipped c
  obtain ⟨other, smallPath⟩ := path small.toCall
  have same : Crypto.Poly1305.RISCV64.PublicFlow initialRegisters small.cpu c.cpu := by
    constructor <;> (first | rfl | intros; rfl)
  have trace := smallPath.observations_eq.trans ((public_trace same).trans replay.observations_eq.symm)
  have allowed := smallPath.borrowed_accesses small.permissions
  rw [trace] at allowed
  obtain ⟨out, native, agreement⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun step found a present => within_scope (allowed step found a present))
    (fun j fits => c.code_borrowed j (by change _ < byteLength Standard.riscvInstructions + 2; omega))
  exact ⟨out, events, replay, native, call_result_from_agreement c replay agreement, allowed⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := CallResult
  stepBound := fun _ => stagedCode.length
  scheduled := fun {base} c env events out => ScheduledExecution Standard.riscvInstructions base env.schedule 0 c.cpu stagedCode events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution Standard.riscvInstructions base env.schedule 0 c.cpu stagedCode events out ∧ cost = (events.map profile).sum
  samePublic a b := Crypto.Poly1305.RISCV64.PublicFlow initialRegisters a.cpu b.cpu

private theorem access_record {base : Addr} (c : Call base) {events : List (List Access)}
    (allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  intro e yes a mem
  obtain ⟨access, seen, rfl⟩ := List.mem_map.mp mem
  exact allowed e yes access seen

def symbolicRequirements := specification.requirements

private theorem symbolic_equal : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, replay, run, result, allowed⟩ := scheduled c env
    exact ⟨out, events, run, replay.event_count.le, result, access_record c allowed⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, replayA, nativeA, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, replayB, nativeB, _, _⟩ := scheduled b envB
    have trace : eventsA = eventsB := replayA.observations_eq.trans ((public_trace same).trans replayB.observations_eq.symm)
    rw [← trace] at nativeB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

structure SailEnvironment {base : Addr} (c : Call base) where
  legacy : Environment c
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ChunkCodePlacement Standard.riscvInstructions base c.cpu.mem
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

private theorem SailEnvironment.executable {base : Addr} {c : Call base}
    (env : SailEnvironment c) (tick : Nat) (cpu : CPU)
    (before : cpu.mem.canExec base (byteLength Standard.riscvInstructions + 2) = true) :
    (env.legacy.schedule.advance tick cpu).canExec base (byteLength Standard.riscvInstructions + 2) = true := by
  have cells (j : Nat) (within : j < byteLength Standard.riscvInstructions + 2) :=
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
      (fun j fit => c.code_borrowed j (by change _ < byteLength Standard.riscvInstructions + 2; omega))
      env.executable (by
        intro step member a belongs kind
        exact data_window_of_scope (allowed step (observed ▸ member) a belongs) env.ram kind)
    exact ScheduledExecution.to_sail native place operand_forms
      (fun m i profile within => sail_certificate m i profile within) env.board env.initial

end Crypto.BlsFpMul.RISCV64.StandardCall.Ambient

namespace Crypto.BlsFpMul.RISCV64.StandardCall.Ambient.bls_fp_mul_standard

def requirements : Crypto.Baseline.Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  sailTransfer.equal symbolic_equal (fun _ _ => 1) (fun checked => checked.1)

#print axioms equal

end Crypto.BlsFpMul.RISCV64.StandardCall.Ambient.bls_fp_mul_standard
