import Proofs.SHA512Blocks.ARM64OrdinaryUniform
import Proofs.SHA512OneShot.ARM64Observed
import Proofs.SHA512OneShot.EthLibDigest

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (CPUProjection SameCellsOn projection_read64 read8_of_cell
  caller_region_contains_offset InstructionObservation observedAccessEvent)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (upstream upstream_agrees)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512Final.ARM64 (FramedSchedule)
open Crypto.Keccak256 (logicalPermission)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def physicalPolicy {base : Word} (call : Invocation base) : Word → Option Arm64.Perm :=
  match call.physicalImage with
  | none => logicalPermission call.memory call.message
  | some _ => replayPermission call.memory call.message call.state.mem

private theorem observed_start {base : Word} (call : Invocation base) :
    memoryView (physicalPolicy call) call.state.mem = call.view.mem := by
  cases eq : call.physicalImage <;>
    simp only [physicalPolicy, Invocation.view, Invocation.replayMem, eq,
      restrictedImage, Crypto.Keccak256.logicalMemory]

private theorem physicalPolicy_stable {base : Word} (call : Invocation base) (p : Word) (f : Arm64.Perm)
    (member : f ∈ physicalPolicy call p) : f.lazyFree = false := by
  cases eq : call.physicalImage
  · apply logical_policy_stable
    simpa only [physicalPolicy, eq] using member
  · simp only [physicalPolicy, eq, replayPermission] at member
    split at member
    · split at member
      · split at member <;> (simp [Arm64.Perm.rx, Arm64.Perm.ro] at member; subst f; rfl)
      · contradiction
    · exact logical_policy_stable _ _ _ _ member

structure NativeCall (base : Word) extends Invocation base where
  grants : PermissionView (physicalPolicy toInvocation) toInvocation.state.mem

private theorem physicalPolicy_rights {base : Word} (call : NativeCall base) (mem : Arm64.Memory) :
    ScopedPermissions call.memory.scope (memoryView (physicalPolicy call.toInvocation) mem) :=
  call.scoped.transport (fun p =>
    (memoryView_perm_copy _ mem call.state.mem p).trans
      (congrArg (fun m : Arm64.Memory => m.perm p) (observed_start call.toInvocation)))

structure NativeResult {base : Word} (call : NativeCall base) (out : Arm64.State) : Prop where
  digest : ∀ i : Fin 64, out.mem.read8 (call.state.readReg64 .x1 + BitVec.ofNat 64 i.val) =
    (upstream call.message).2[i.val].toBitVec
  abi : OrdinaryABI call.state out
  vectors : out.vregs = call.state.vregs
  shared : ∀ p, call.memory.scope.shared p → out.mem.cells p = call.state.mem.cells p

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := NativeCall
  Environment := fun call => call.toInvocation.env
  Profile := fun _ => Unit
  scope := fun call => call.memory.scope
  accesses event := [observedAccessEvent event]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := NativeResult
  stepBound call := 16000 * (call.message.bytes.size / 128) + 35200
  scheduled := fun call env events out => ∀ fpcr, FramedSchedule env 0 ⟨call.state, fpcr⟩ events ⟨out, fpcr⟩
  costed := fun call env _ events out units =>
    (∀ fpcr, FramedSchedule env 0 ⟨call.state, fpcr⟩ events ⟨out, fpcr⟩) ∧ units = events.length ∧ units ≤ 16000 * (call.message.bytes.size / 128) + 35200
  samePublic := fun a b => Invocation.PubliclyAgrees a.toInvocation b.toInvocation

private theorem lift_native {base : Word} (call : NativeCall base) (env : call.toInvocation.env) {events}
    (replay : LinkedReplay call.view events call.out) :
    ∃ out, specification.scheduled call env events out ∧ NativeResult call out := by
  have project (s : Arm64.State) (m : Arm64.Memory) :
      CPUProjection (s.setMem m) = CPUProjection s := by cases s; rfl
  have regs : CPUProjection call.view = CPUProjection call.state :=
    project call.state call.replayMem
  obtain ⟨out, run, cells, abi, vectors, preserved⟩ := native_observed_schedule
    (physicalPolicy_stable call.toInvocation) (physicalPolicy_rights call) replay call.scoped env 0
    call.state regs (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p)
       (observed_start call.toInvocation).symm) call.grants (ordinaryABI call.toInvocation)
  refine ⟨out, run, ⟨?_, abi, vectors, ?_⟩⟩
  · intro i
    let p := call.state.readReg64 .x1 + BitVec.ofNat 64 i.val
    have inside : call.memory.digest.Contains p :=
      caller_region_contains_offset _ call.caller.memory.digestValid _ i.isLt
    have reg : call.view.readReg64 .x1 = call.state.readReg64 .x1 := by
      simpa only [projection_read64] using congrArg (fun s => s.readReg64 .x1) regs
    rw [upstream_agrees]
    have digest := (ordinaryWrapper_replays call.toInvocation).digest i
    rw [reg] at digest
    exact (read8_of_cell p (cells p (.inr (.inl inside))).symm).trans digest
  · intro p held
    apply preserved p held
    intro writes
    rcases held with input | image <;> rcases writes with output | frame
    · exact call.caller.memory.digestInput p ⟨output, input⟩
    · exact call.caller.memory.frameInput p ⟨frame, input⟩
    · exact call.caller.memory.digestImage p ⟨output, image⟩
    · exact call.caller.memory.frameImage p ⟨frame, image⟩

private theorem complete : specification.Complete := by
  intro base call env
  let c := call.toInvocation
  have same : c.PubliclyAgrees c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨events, native, _, bound⟩ := ordinaryWrapper_uniform c c same
  obtain ⟨out, scheduled, result⟩ := lift_native call env native
  refine ⟨out, events, scheduled, bound, result, ?_⟩
  intro event present access member
  exact (List.mem_singleton.mp member).symm ▸ native.borrowed_accesses c.scoped event present

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, traceA, traceB, count⟩ := ordinaryWrapper_uniform a.toInvocation b.toInvocation same
  obtain ⟨outA, runA, _⟩ := lift_native a envA traceA
  obtain ⟨outB, runB, _⟩ := lift_native b envB traceB
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl, count⟩, ⟨runB, rfl, same.length ▸ count⟩⟩

namespace sha512

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512
end Crypto.SHA512OneShot.ARM64
