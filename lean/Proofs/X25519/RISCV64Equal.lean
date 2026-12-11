import Proofs.X25519.RISCV64BoundaryReplay
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (instruction Op)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (out.reg 10, (destinationWords c.cpu out).bytes) =
    let expected := referenceResult (scalarWords c.cpu).bytes (coordinateWords c.cpu).bytes
      (destinationWords c.cpu c.cpu).bytes
    (BitVec.ofNat 64 expected.1.code, expected.2)
  pc : out.pc = c.cpu.reg 1
  sp : out.reg 2 = c.cpu.reg 2
  saved : ∀ j : Fin 13, out.reg savedRegs[j.val]! = c.cpu.reg savedRegs[j.val]!
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  outside : ∀ p, (scopeOf base c.cpu).protected p → ¬(allocation c.cpu).Contains p → ¬(outputRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def Invocation.executed {base : Addr} (c : Invocation base) (env : c.Env) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, OpSchedule instruction Op.width Op.step Op.accesses env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

private theorem native_result_preserved {base : Addr} (c : Invocation base) {serial out : CPU}
    (native : NativeResult c serial) (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → serial.reg r = c.cpu.reg r)
    (kept : BorrowAgreement (scopeOf base c.cpu).protected serial out) : Result c out := by
  have reg (r : Reg) : out.reg r = serial.reg r := by rw [CPU.reg, CPU.reg, kept.registers]
  have words : destinationWords c.cpu out = destinationWords c.cpu serial := by
    unfold destinationWords
    apply readWords_of_cells
    intro j fit
    have scope := caller_region_contains_offset _ c.outputValid j fit
    exact (kept.memory _ (Or.inr (Or.inr scope))).symm
  refine ⟨?_, kept.pc.symm.trans native.pc, (reg _).trans native.sp,
    fun j => (reg _).trans (native.saved j), fun r h => (reg r).trans (platform r h), ?_⟩
  · rw [reg, words]
    exact native.value
  · intro p held stack output
    exact (kept.memory p held).symm.trans (native.outside p stack output)

private theorem scheduled_result {base : Addr} (c : Invocation base) (env : c.Env)
    {serial : CPU} {events : List (List Access)} (replay : NativePath base c.cpu events serial)
    (native : NativeResult c serial) :
    ∃ out, c.executed env events out ∧ Result c out := by
  have obs := replay.borrowed c.permissions
  have initial : BorrowAgreement (scopeOf base c.cpu).protected c.cpu c.cpu :=
    ⟨rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨machine, out, runs, kept, agrees, systems⟩ :=
    replay.to_sail env.schedule c.images c.scope_code c.ram obs 0 initial env.board env.initial
  exact ⟨out, ⟨machine, runs, agrees, systems⟩, native_result_preserved c native replay.platform kept⟩

def instructionBound : Nat := 1400000

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => (List Access) → Nat
  scope := fun {base} c => scopeOf base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Invocation.executed
  costed := fun call env weight events out cost => call.executed env events out ∧ cost = (events.map weight).sum
  samePublic := Invocation.publiclyAgrees

namespace x25519

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  apply specification.equal
  · intro base c env
    have same : c.publiclyAgrees c := ⟨rfl, rfl⟩
    obtain ⟨_, _, events, native, _, result, _, bound⟩ := boundary_paired c c same
    obtain ⟨out, run, confirmed⟩ := scheduled_result c env native result
    refine ⟨out, events, run, bound, confirmed, ?_⟩
    intro e present access member
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
    exact native.borrowed c.permissions e present a inside
  · intro base a b envA envB same weight
    obtain ⟨_, _, events, nativeA, nativeB, resultA, resultB, _⟩ := boundary_paired a b same
    obtain ⟨outA, runA, _⟩ := scheduled_result a envA nativeA resultA
    obtain ⟨outB, runB, _⟩ := scheduled_result b envB nativeB resultB
    exact ⟨outA, outB, events, (events.map weight).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro _
    exact fun _ => 1
  · intro base call env profile events out cost run
    exact run.1

end x25519

end Crypto.X25519.Ladder.RISCV64
