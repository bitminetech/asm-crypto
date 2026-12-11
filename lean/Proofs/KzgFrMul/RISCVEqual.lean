import Proofs.BlsFp6Mul.RISCVMemoryView
import Proofs.KzgFrMul.RISCVResult
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (SailTransfer within_scope)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.Poly1305.RISCV64 (Op CodeGrants Replay ScheduledExecution execute observations fragment_replay)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 12000 in
private theorem native_path {base : Addr} (c : Invocation base) :
    ∃ events, Replay riscvInstructions base c.cpu program events (execute program c.cpu) := by
  have runnable : c.cpu.mem.canExec base (byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.executable j (by
      change j < byteLength riscvInstructions + 2
      omega)
  have entry : CodeGrants riscvInstructions base c.cpu := ⟨c.codeAlign, runnable⟩
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay image_checked pc c.code entry (call_grants c.cpu c.data)
private noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (restrictMem (scope base c.cpu) c.cpu.mem)

private theorem restrict_read_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.protected p) (allowed : m.canRead p 1 = true) :
    (restrictMem sc m).canRead p 1 = true :=
  (restricted_read (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private theorem restrict_write_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.exclusive p) (allowed : m.canWrite p 1 = true) :
    (restrictMem sc m).canWrite p 1 = true :=
  (restricted_write (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private noncomputable def borrowedCall {base : Addr} (c : Invocation base) : Invocation base where
  cpu := borrowedCPU c
  pc := c.pc
  code := by
    change Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec
      ((restrictMem (scope base c.cpu) c.cpu.mem).read8 p)) base riscvInstructions
    simpa only [restricted_read8] using c.code
  codeValid := c.codeValid
  codeAlign := c.codeAlign
  executable := (restricted_exec c.code_borrowed).trans c.executable
  regions := ⟨c.regions.stack, c.regions.result, c.regions.left, c.regions.right, c.regions.constants,
    c.regions.resultSeparate, c.regions.leftSeparate, c.regions.rightSeparate, c.regions.constantsSeparate⟩
  separated := c.separated
  stackAlign := c.stackAlign
  linkAlign := c.linkAlign
  leftAlign := c.leftAlign
  rightAlign := c.rightAlign
  resultAlign := c.resultAlign
  constantsAlign := c.constantsAlign
  leftRead p h := restrict_read_byte (sc := scope base c.cpu) (.inl (.inr (.inr (.inl h)))) (c.leftRead p h)
  rightRead p h := restrict_read_byte (sc := scope base c.cpu) (.inl (.inr (.inr (.inr h)))) (c.rightRead p h)
  constantsRead p h := restrict_read_byte (sc := scope base c.cpu) (.inl (.inr (.inl h))) (c.constantsRead p h)
  resultWrite p h := restrict_write_byte (sc := scope base c.cpu) (.inl h) (c.resultWrite p h)
  stackRead p h := restrict_read_byte (sc := scope base c.cpu) (.inr (.inr h)) (c.stackRead p h)
  stackWrite p h := restrict_write_byte (sc := scope base c.cpu) (.inr h) (c.stackWrite p h)
  constants := by simpa only [borrowedCPU, CPU.write, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using c.constants
  inverse := by simpa only [borrowedCPU, CPU.write, restricted_read64] using c.inverse
  returnSuffix i := by simpa only [borrowedCPU, CPU.write, restricted_read8] using c.returnSuffix i
  rightBound := by simpa only [borrowedCPU, CPU.write, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64] using c.rightBound

set_option maxRecDepth 12000 in
private theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay riscvInstructions base c.cpu program events (execute program c.cpu) ∧
      ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program events out ∧ Result c out ∧
      ∀ step ∈ events, ∀ a ∈ step, CallAccess (scope base c.cpu) (memoryEvent a) := by
  obtain ⟨events, replay⟩ := native_path c
  obtain ⟨viewEvents, view⟩ := native_path (borrowedCall c)
  have same : Crypto.Poly1305.RISCV64.PublicFlow initialRegisters c.cpu (borrowedCPU c) :=
    ⟨rfl, fun _ _ => rfl⟩
  have trace := replay.observations_eq.trans ((public_trace same).trans view.observations_eq.symm)
  have allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
    rw [trace]
    exact view.borrowed_accesses (restricted_scope _ _)
  obtain ⟨out, native, agreement⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun step found a present => within_scope (allowed step found a present))
    (fun j fits => c.code_borrowed j (by change _ < byteLength riscvInstructions + 2; omega))
  exact ⟨out, events, replay, native, result_from_agreement c replay agreement, allowed⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => program.length
  scheduled := fun {base} c env events out => ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution riscvInstructions base env.schedule 0 c.cpu program events out ∧ cost = (events.map profile).sum
  samePublic a b := Crypto.Poly1305.RISCV64.PublicFlow initialRegisters a.cpu b.cpu

private theorem access_record {base : Addr} (c : Invocation base) {events : List (List Access)}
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

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  codeWindow : RAMWindow base (byteLength riscvInstructions + 2)
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 16384 in
private theorem packedCode : (riscvInstructions.all fun chunk =>
    chunk.size == (if (chunk[1]!.toBitVec.append chunk[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2)) = true := by
  decide +kernel

private theorem SailEnvironment.placement {base : Addr} {c : Invocation base}
    (env : SailEnvironment c) : ChunkCodePlacement riscvInstructions base c.cpu.mem :=
  ⟨env.codeWindow, c.executable, fun chunk member => beq_iff_eq.mp (List.all_eq_true.mp packedCode chunk member)⟩

private theorem SailEnvironment.executable {base : Addr} {c : Invocation base}
    (env : SailEnvironment c) (tick : Nat) (cpu : CPU)
    (before : cpu.mem.canExec base (byteLength riscvInstructions + 2) = true) :
    (env.legacy.schedule.advance tick cpu).canExec base (byteLength riscvInstructions + 2) = true := by
  have cells (j : Nat) (within : j < byteLength riscvInstructions + 2) :=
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
      (fun j fit => c.code_borrowed j (by change _ < byteLength riscvInstructions + 2; omega))
      env.executable (by
        intro step member a belongs kind
        exact data_window_of_scope (allowed step (observed ▸ member) a belongs) env.ram kind)
    exact ScheduledExecution.to_sail native place operand_forms
      (fun m i profile within => sail_certificate m i profile within) env.board env.initial

end Crypto.Kzg.FrMul.RISCV64

namespace Crypto.Kzg.FrMul.RISCV64.kzg_fr_mul

def requirements : Crypto.Baseline.Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  sailTransfer.equal symbolic_equal (fun _ _ => 1) (fun checked => checked.1)

#print axioms equal

end Crypto.Kzg.FrMul.RISCV64.kzg_fr_mul
