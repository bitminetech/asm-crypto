import Proofs.Secp256k1PointAffine.RISCVTraceBound
import Proofs.Secp256k1PointAffine.RISCVPlatform
import Proofs.Secp256k1PointAffine.RISCVSail
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay Scheduled)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer within_scope frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 19500
set_option maxHeartbeats 9000000

def codeRegion (base : Addr) (r : Image) : Region :=
  ⟨(imagesAt base).address r, byteLength ((imagesAt base).bytes r) + 2⟩

def borrowScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ r : Image, (codeRegion base r).Contains p) ∨
    (modulusTable base).Contains p ∨ (exponentTable base).Contains p ∨
    (inputBuffer s).Contains p
  exclusive p := (stackBuffer s).Contains p ∨ (outputBuffer s).Contains p

structure Call (base : Addr) where
  cpu : CPU
  invocation : Invocation base cpu
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem
  codeExtent : ∀ r, (codeRegion base r).Valid

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (borrowScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (borrowScope base c.cpu) (event tick state)

private theorem code_held {base : Addr} (c : Call base) (r : Image) (i : Nat)
    (inside : i < byteLength ((imagesAt base).bytes r) + 2) :
    (borrowScope base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) i inside⟩)

structure ScheduledResult {base : Addr} (c : Call base) (out : CPU) : Prop where
  output : readPair out c.cpu = reference c.invocation.inputPoint
  success : out.reg 10 = 0
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem result_agrees {base : Addr} (c : Call base) {serial out : CPU} {events}
    (path : Replay (imagesAt base) c.cpu events serial)
    (result : Result c.cpu serial c.invocation.inputPoint)
    (same : BorrowAgreement (borrowScope base c.cpu).protected serial out) : ScheduledResult c out := by
  have regs (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, (regs _).trans result.success, same.pc.symm.trans result.returns, (regs _).trans result.stack,
    fun i => (regs _).trans (result.registers i), ?_, ?_⟩
  · have held (p : Addr) (inside : (outputBuffer c.cpu).Contains p) : out.mem.cells p = serial.mem.cells p :=
      (same.memory p (.inr (.inr inside))).symm
    have left := Crypto.P256.PointLoad.read_limbs_on c.invocation.output.extent held 0
      (by change 0 + 32 ≤ 64; decide)
    have right := Crypto.P256.PointLoad.read_limbs_on c.invocation.output.extent held 32
      (by change 32 + 32 ≤ 64; decide)
    have result := result.output
    unfold readPair at result ⊢
    have x : readLimbs out.mem (outputBuffer c.cpu).base = readLimbs serial.mem (outputBuffer c.cpu).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using left
    have y : readLimbs out.mem ((outputBuffer c.cpu).base + 32#64) =
        readLimbs serial.mem ((outputBuffer c.cpu).base + 32#64) := right
    rw [x, y]
    exact result
  · intro r h
    exact (regs r).trans (linked_platform path c.invocation.code r h)
  · intro p held notOwned
    exact (same.memory p held).symm.trans (result.outside p (fun s => notOwned (.inl s)) (fun d => notOwned (.inr d)))

private theorem realize {base : Addr} (c : Call base) (env : c.Environment)
    {serial : CPU} {events} (path : Replay (imagesAt base) c.cpu events serial)
    (result : Result c.cpu serial c.invocation.inputPoint) :
    ∃ actual, Scheduled (imagesAt base) env.schedule 0 c.cpu events actual ∧ ScheduledResult c actual ∧
      ∀ step ∈ events, ∀ a ∈ step.map memoryEvent, CallAccess (borrowScope base c.cpu) a := by
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out, run, same⟩ := path.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e seen a present => within_scope (rights e seen a present)) (fun r i inside => code_held c r i (by omega))
  refine ⟨out, run, result_agrees c path result same, ?_⟩
  intro step seen a granted
  obtain ⟨access, present, rfl⟩ := List.mem_map.mp granted
  exact rights step seen access present

def symbolic : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => borrowScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := ScheduledResult
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => Scheduled (imagesAt base) env.schedule 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    Scheduled (imagesAt base) env.schedule 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SameEntry a.cpu b.cpu

theorem complete : symbolic.Complete := by
  intro base c env
  obtain ⟨state, child, path, result, _⟩ := c.invocation.execute
  obtain ⟨actual, native, correct, rights⟩ := realize c env path result
  exact ⟨actual, _, native, transcript_bound c.cpu state child, correct, rights⟩

theorem paired : OwnedTiming symbolic := by
  intro base a b envA envB same profile
  obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ := a.invocation.execute_pair b.invocation same
  obtain ⟨actualA, runA, _, rightsA⟩ := realize a envA pathA resultA
  obtain ⟨actualB, runB, _, rightsB⟩ := realize b envB pathB resultB
  exact ⟨actualA, actualB, events, (events.map profile).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩, rightsA, rightsB⟩

structure SailEnvironment {base : Addr} (c : Call base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ r, ChunkCodePlacement ((imagesAt base).bytes r) ((imagesAt base).address r) c.cpu.mem
  ram : ∀ p, (borrowScope base c.cpu).protected p → RAMWindow p 1

def sailTransfer : PlacedSailTransfer symbolic where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {c} env events out machine =>
    SailRun env.legacy.schedule 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine
  realize := by
    intro base c env events out native rights
    have granted (e : List Access) (seen : e ∈ events) (a : Access) (present : a ∈ e) :
        CallAccess (borrowScope base c.cpu) (memoryEvent a) :=
      rights e seen _ (List.mem_map.mpr ⟨a, present, rfl⟩)
    exact scheduled_transfer_preserves_system native c.invocation.code env.placement (code_held c) env.ram granted env.board env.initial

namespace secp256k1_point_affine

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete paired (fun _ _ => 1) (fun timed => timed.1)

#print axioms equal

end secp256k1_point_affine
end Crypto.Secp256k1.PointAffine.RISCV64
