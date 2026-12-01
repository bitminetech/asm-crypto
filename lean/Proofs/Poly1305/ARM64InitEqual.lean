import Proofs.Poly1305.ARM64InitTrace
import Proofs.Poly1305.ARM64Scheduling
import Proofs.Poly1305.Key
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)

def stateRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 64⟩
def keyRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def initImageRegion (base : Word) : Region := ⟨base, 76⟩

def initScope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (keyRegion s).Contains p ∨ (initImageRegion base).Contains p
  exclusive p := (stateRegion s).Contains p

structure InitInvocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  code : (initImage base).CodeLoaded cpu.mem
  running : cpu.status = .Running
  stackAligned : cpu.spAligned = true
  stateAligned : (stateRegion cpu).base.toNat % 8 = 0
  keyAligned : (keyRegion cpu).base.toNat % 8 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stateExtent : (stateRegion cpu).Valid
  keyExtent : (keyRegion cpu).Valid
  imageExtent : (initImageRegion base).Valid
  stateKey : (stateRegion cpu).Disjoint (keyRegion cpu)
  stateImage : (stateRegion cpu).Disjoint (initImageRegion base)
  keyRead : ∀ p, (keyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (stateRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (initScope base cpu) cpu.mem

def InitInvocation.Environment {base : Word} (call : InitInvocation base) :=
  BorrowEnvironment (initScope base call.cpu) (fun _ => True)

private theorem InitInvocation.entry {base : Word} (call : InitInvocation base) : InitMemory call.cpu := by
  constructor
  · intro i hi
    exact caller_region_read _ _ call.keyExtent call.keyRead (i * 8) 8 (by change _ ≤ 32; omega)
  · intro i hi
    exact caller_region_write _ _ call.stateExtent call.stateWrite (i * 8) 8 (by change _ ≤ 64; omega)

def stateLimb (entry out : Arm64.State) (i : Nat) : Word :=
  out.mem.read64 ((stateRegion entry).base + BitVec.ofNat 64 (8 * i))

structure InitResult {base : Word} (call : InitInvocation base) (out : Arm64.State) : Prop where
  limbs : ∀ i < 8, stateLimb call.cpu out i =
    initWord (readKeyWords call.cpu.mem (keyRegion call.cpu).base) i
  clamped : packWords (stateLimb call.cpu out 3) (stateLimb call.cpu out 4) =
    EthLib.Cryptography.ChaCha20Poly1305.clampR (Crypto.ChaCha20.readBytes call.cpu.mem (keyRegion call.cpu).base 32)
  addend : packWords (stateLimb call.cpu out 6) (stateLimb call.cpu out 7) =
    EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 16 =>
      (Crypto.ChaCha20.readBytes call.cpu.mem (keyRegion call.cpu).base 32)[16 + i.val]'(by omega))
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  unchanged : ∀ p, (initScope base call.cpu).protected p → ¬(stateRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

theorem init_abi (s : Arm64.State) :
    ModeledCPUABI s ((initialized s).setPC (s.readReg64 .lr)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  funext i
  have distinct : ∀ j : Fin 13, let r := BitVec.ofNat 5 (18 + j.val);
      r ≠ 2#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 31#5 := by decide +kernel
  obtain ⟨h2, h3, h4, h5, h6, h31⟩ := distinct i
  simp [nonvolatile, initialized, clampedKey, loadedKey, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, h2, h3, h4, h5, h6, h31]

private theorem init_result {base : Word} (call : InitInvocation base) (out : Arm64.State)
    (cpu : CPUProjection ((initialized call.cpu).setPC (call.cpu.readReg64 .lr)) = CPUProjection out)
    (cells : SameCellsOn (initScope base call.cpu).protected (initialized call.cpu).mem out.mem) :
    InitResult call out := by
  let serial := (initialized call.cpu).setPC (call.cpu.readReg64 .lr)
  have limb (i : Nat) (hi : i < 8) : stateLimb call.cpu out i =
      initWord (readKeyWords call.cpu.mem (keyRegion call.cpu).base) i := by
    have same : stateLimb call.cpu out i = stateLimb call.cpu serial i := by
      apply read64_eq_of_cells
      intro k
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (cells _ (.inr (caller_region_contains_offset _ call.stateExtent _ (by
        change 8 * i + k.val < 64
        have := k.isLt
        omega)))).symm
    rw [same]
    exact initStateMemory_limb _ _ _ i hi
  have modeled := init_abi call.cpu
  refine ⟨limb, ?_, ?_, (congrArg Arm64.State.pc cpu).symm,
    (congrArg Arm64.State.status cpu).symm.trans call.running, ?_, ?_⟩
  · rw [limb 3 (by decide), limb 4 (by decide)]
    exact readKeyWords_clamp _ _
  · rw [limb 6 (by decide), limb 7 (by decide)]
    exact readKeyWords_addend _ _
  · refine ⟨?_, (congrArg Arm64.State.sp cpu).symm.trans modeled.stack,
      (congrArg Arm64.State.vregs cpu).symm.trans modeled.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans modeled.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans modeled.threadPointer⟩
    trans nonvolatile serial
    · funext i
      simpa only [projection_read64] using
        congrArg (fun s : Arm64.State => s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) cpu.symm
    · exact modeled.nonvolatile
  · intro p held outside
    exact (cells p held).symm.trans (initStateMemory_frame _ _ _ _
      (caller_outside_delta (stateRegion call.cpu) call.stateExtent p outside))

private theorem scheduled_init {base : Word} (call : InitInvocation base) (env : call.Environment) :
    ∃ out obs,
      Replay (initImage base) call.cpu initProgram obs ((initialized call.cpu).setPC (call.cpu.readReg64 .lr)) ∧
      ScheduledExecution (initImage base) env 0 call.cpu obs out ∧ obs.length ≤ 19 ∧ InitResult call out ∧
      ∀ e ∈ obs, CallAccess (initScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨obs, replay⟩ := init_replay call.cpu call.entry call.code call.pc call.running
  have allowed := checkStraightLine_permitted init_image_checked
  obtain ⟨out, actual, cpu, cells⟩ := replay.scheduled allowed env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨out, obs, replay, actual, by rw [replay.event_count]; decide,
    init_result call out cpu cells, replay.borrowed_accesses allowed call.permissions⟩

def initSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := InitInvocation
  Environment := InitInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => initScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := InitResult
  stepBound := fun _ => 19
  scheduled := fun {base} call env events out => ScheduledExecution (initImage base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (initImage base) env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := SameHelperAddresses a.cpu b.cpu

namespace poly1305_init

def requirements : Stateless.Requirements := initSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine initSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_init call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_init a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_init b envB
    rw [← init_public_trace serialA serialB same] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_init
end Crypto.Poly1305.ARM64
