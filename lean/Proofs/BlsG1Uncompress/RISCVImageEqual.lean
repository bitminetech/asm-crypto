import Proofs.BlsG1Uncompress.RISCVAmbientPair
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)

structure Invocation (base : Addr) where
  cpu : CPU
  atEntry : cpu.pc = base
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  memory : CallerMemory cpu
  image : CallerImage base cpu
  writableOutput : OutputWritable cpu

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailReplay env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

structure ImageResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  result : SerialResult c.cpu out
  abi : SerialABI c.cpu out
  returned : out.pc = c.cpu.reg 1#5
  fixed : ∀ r, Fixed r → out.reg r = c.cpu.reg r
  readonly : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p
  rollback : Crypto.BlsG1Uncompress.reference (callerBytes c.cpu) = none →
    ∀ p, (callerOutput c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p


private theorem aligned_link (p : Addr) (aligned : p.toNat % 2 = 0) : p &&& ~~~(1#64) = p := by
  have clear : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change p.toNat &&& (2 ^ 1 - 1) = 0
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans aligned
  calc
    p &&& ~~~(1#64) = (p &&& ~~~(1#64)) ||| (p &&& 1#64) := by rw [clear, BitVec.or_zero]
    _ = p &&& (~~~(1#64) ||| 1#64) := by rw [BitVec.and_or_distrib_left]
    _ = p := by rw [BitVec.not_or_self, BitVec.and_allOnes]

private theorem ImageResult.ofSail {base : Addr} (c : Invocation base) (env : c.Environment)
    {events : List (List Access)} {final : Machine} {out : CPU}
    (h : SailResult base c.cpu env.schedule 0 env.machine events final out) :
    ImageResult c out :=
  ⟨h.result, h.abi, h.abi.address.trans (aligned_link _ c.returnAligned), h.fixed, h.readonly, h.rollback⟩

def imageSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := ImageResult
  stepBound := fun _ => instructionBound
  scheduled := SailExecution
  costed := fun c env profile events out cost =>
    SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace image

def requirements : Stateless.Requirements := imageSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine imageSpecification.equal ?_ ?_ (fun _ _ => 1) (fun execution => execution.1)
  · intro base c env
    obtain ⟨events, final, _, out, _, count, h, _⟩ :=
      ambient_paired c.atEntry c.atEntry ⟨rfl, rfl, rfl, rfl, rfl⟩ c.memory c.memory c.image c.image
        env.ram env.ram env.schedule env.schedule c.writableOutput c.writableOutput 0
        env.board env.board env.initial env.initial
    refine ⟨out, events, ⟨final, h.replay, h.final, h.system⟩, count, ImageResult.ofSail c env h, ?_⟩
    intro e he a ha
    obtain ⟨access, hit, rfl⟩ := List.mem_map.mp ha
    exact h.owned e he access hit
  · intro base a b envA envB same profile
    obtain ⟨events, finalA, finalB, outA, outB, _, left, right⟩ :=
      ambient_paired a.atEntry b.atEntry same a.memory b.memory a.image b.image
        envA.ram envB.ram envA.schedule envB.schedule a.writableOutput b.writableOutput 0
        envA.board envB.board envA.initial envB.initial
    exact ⟨outA, outB, events, (events.map profile).sum,
      ⟨⟨finalA, left.replay, left.final, left.system⟩, rfl⟩,
      ⟨⟨finalB, right.replay, right.final, right.system⟩, rfl⟩⟩

#print axioms equal

end image
end Crypto.BlsG1Uncompress.RISCV64
