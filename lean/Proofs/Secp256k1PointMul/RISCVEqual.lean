import Proofs.Secp256k1PointMul.RISCVPublic
import Proofs.Secp256k1PointMul.RISCVSail
import Proofs.Secp256k1PointMul.RISCVPlatform
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 22000
set_option maxHeartbeats 13000000

def borrowScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (input s).Contains p ∨ (exponent s).Contains p ∨ (tableAt base).Contains p ∨
    ∃ image, (codeRegion base image).Contains p
  exclusive p := (frame s).Contains p ∨ (output s).Contains p

structure Call (base : Addr) where
  cpu : CPU
  invocation : Invocation base cpu
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement ((imagesAt base).bytes i) ((imagesAt base).address i) cpu.mem
  point : Point
  raw : PointAdd.RISCV64.pointAt cpu (input cpu).base = residues point

structure SailEnvironment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (borrowScope base c.cpu).protected
  ram : ∀ p, (borrowScope base c.cpu).protected p → RAMWindow p 1
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (borrowScope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

def SailExecution {base : Addr} {c : Call base} (env : SailEnvironment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, Crypto.RISCV64.SailPort.OpSchedule Crypto.X25519.Invert.RISCV64.callerInstruction
    Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.Op.step
    Crypto.X25519.Invert.RISCV64.Op.accesses env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure ScheduledResult {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : PointAdd.RISCV64.pointAt out (output c.cpu).base =
    residues (reference (readLimbs c.cpu.mem (exponent c.cpu).base).value c.point)
  stack : out.reg 2#5 = c.cpu.reg 2#5
  pc : out.pc = c.cpu.reg 1#5
  success : out.reg 10 = 0
  savedRegs : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem realize {base : Addr} (c : Call base) (env : SailEnvironment c) {ideal : CPU} {events : List (List Access)}
    (path : Replay (imagesAt base) c.cpu events ideal)
    (result : Result c.cpu ideal (reference (readLimbs c.cpu.mem (exponent c.cpu).base).value c.point)) :
    ∃ actual, SailExecution env events actual ∧ ScheduledResult c actual ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (borrowScope base c.cpu) a := by
  have borrowed := path.borrowed_accesses c.permissions
  have held (r : Image) (j : Nat) (fit : j < byteLength ((imagesAt base).bytes r) + 2) :
      (borrowScope base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inr ⟨r, caller_region_contains_offset (codeRegion base r)
      (c.invocation.codeExtent r) j fit⟩)))
  obtain ⟨actual, scheduled, agreement⟩ := path.scheduled env.schedule 0
    (BorrowAgreement.refl _ _) (fun e he a ha => within_scope (borrowed e he a ha))
    (fun r j fit => held r j (by omega))
  obtain ⟨machine, sail, agrees, system⟩ := scheduled_transfer_preserves_system scheduled c.invocation.loaded
    c.placement held env.ram borrowed env.board env.initial
  have read p (inside : (output c.cpu).Contains p) : actual.mem.cells p = ideal.mem.cells p :=
    (agreement.memory p (.inr (.inr inside))).symm
  have out := point_stable c.invocation.outputWrite.valid rfl read
  have reg r : actual.reg r = ideal.reg r := by simp only [Crypto.RISCV64.CPU.reg, agreement.registers]
  have gp := keeps_platform path c.invocation.loaded 3#5 (Or.inl rfl)
  have tp := keeps_platform path c.invocation.loaded 4#5 (Or.inr rfl)
  refine ⟨actual, ⟨machine, sail, agrees, system⟩, ⟨out.trans result.value, (reg _).trans result.stack,
    agreement.pc.symm.trans result.pc, (reg _).trans result.success, fun i => (reg _).trans (result.savedRegs i), (reg _).trans gp,
    (reg _).trans tp, ?_⟩, ?_⟩
  · intro p belongs outside
    exact (agreement.memory p belongs).symm.trans
      (result.outside p (fun h => outside (.inl h)) (fun h => outside (.inr h)))
  · intro e present a member
    obtain ⟨access, observed, rfl⟩ := List.mem_map.mp member
    exact borrowed e present access observed

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := SailEnvironment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := ScheduledResult
  stepBound _ := instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := fun a b => PublicInput a.cpu b.cpu

namespace secp256k1_point_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨mid, trace, path, result, rounds, _⟩ := execute_native c.invocation c.point c.raw
    obtain ⟨actual, scheduled, correct, accesses⟩ := realize c env path result
    exact ⟨actual, (entryEvents c.cpu ++ trace) ++ finishEvents mid, scheduled, native_bound rounds, correct, accesses⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ :=
      execute_pair a.invocation b.invocation a.point b.point a.raw b.raw same
    obtain ⟨outA, ranA, _, _⟩ := realize a envA pathA resultA
    obtain ⟨outB, ranB, _, _⟩ := realize b envB pathB resultB
    exact ⟨outA, outB, events, events.length, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_point_mul
end Crypto.Secp256k1.PointMul.RISCV64
