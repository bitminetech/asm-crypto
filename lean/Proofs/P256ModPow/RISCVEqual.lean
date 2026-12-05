import Proofs.P256ModPow.RISCVPublicCall
import Proofs.P256ModPow.RISCVPlatform
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.P256.ModPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Scheduled)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer within_scope frameSlot)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

private theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

private theorem child_observations_length (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.Poly1305.RISCV64.observations, List.length_cons, ih]

private def cycleBound := 2 * (5 + Crypto.P256.ModMul.RISCV64.program.length) + (examineBit ++ [skip]).length + latch.length

private theorem site_bound (site : ProductSite) (s : CPU) :
    (site.trace s).length = 5 + Crypto.P256.ModMul.RISCV64.program.length := by
  have top : (prepare site.isSquare ++ [site.instruction]).length = 5 := by cases site <;> rfl
  simp only [ProductSite.trace, List.length_append, observations_length, child_observations_length, top]

private theorem cycle_bound (s : CPU) : (cycleTrace s).length ≤ cycleBound := by
  unfold cycleTrace productTrace cycleBound
  simp only [List.length_append, site_bound, observations_length]
  split
  · simp only [site_bound]
    omega
  · simp only [List.length_nil]
    omega

attribute [local irreducible] cycle cycleTrace in
private theorem loop_bound (n : Nat) (s : CPU) : (loopTrace n s).length ≤ n * cycleBound := by
  induction n generalizing s with
  | zero => simp [loopTrace]
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.succ_mul]
    have first := cycle_bound s
    have rest := ih (cycle s)
    omega

def stepBound : Nat := enter.length + 256 * cycleBound + leave.length

private theorem Invocation.trace_bound {base : Addr} (c : Invocation base) : c.trace.length ≤ stepBound := by
  simp only [trace, stepBound, List.length_append, observations_length]
  have h := loop_bound 256 c.loopStart
  omega

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scopeAt base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base c.cpu) (event tick state)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  bytes : toLE 32 (readLimbs out.mem (destination c.cpu).base).value = c.expected
  returns : out.pc = c.cpu.reg 1
  stackPointer : out.reg 2 = c.cpu.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(stack c.cpu).Contains p →
    ¬(destination c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem agreed_reg {P : Addr → Prop} {s t : CPU} (agree : BorrowAgreement P s t) (r : Reg) :
    t.reg r = s.reg r := by simp only [CPU.reg, agree.registers]

attribute [local irreducible] Invocation.returned in
private theorem result_from_agreement {base : Addr} (c : Invocation base) {out : CPU}
    (same : BorrowAgreement (scopeAt base c.cpu).protected c.returned out) : Result c out := by
  have restored := c.restored
  refine ⟨c.result_bytes same, same.pc.symm.trans restored.2.1, (agreed_reg same _).trans restored.1,
    fun i => (agreed_reg same _).trans (restored.2.2 i), ?_, ?_⟩
  · intro r kept
    exact (agreed_reg same r).trans (linked_platform c.execution c.code r kept)
  · intro p held noStack noDest
    exact (same.memory p held).symm.trans (c.final_cell p noStack noDest)

private theorem Invocation.execution_accesses {base : Addr} (c : Invocation base) :
    ∀ step ∈ c.trace, ∀ a ∈ step, CallAccess (scopeAt base c.cpu) (memoryEvent a) :=
  c.execution.borrowed_accesses c.permissions

private theorem Invocation.ownership_events {base : Addr} (c : Invocation base) :
    ∀ step ∈ c.trace, ∀ a ∈ step.map memoryEvent, CallAccess (scopeAt base c.cpu) a := by
  intro step seen a granted
  obtain ⟨access, present, rfl⟩ := List.mem_map.mp granted
  exact c.execution_accesses step seen access present

private theorem Invocation.scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, Scheduled (imagesAt base) env.schedule 0 c.cpu c.trace out ∧ Result c out := by
  obtain ⟨out, live, agree⟩ := c.execution.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e seen a present => within_scope (c.execution_accesses e seen a present))
    (fun r j h => c.code_held r j (by omega))
  exact ⟨out, live, result_from_agreement c agree⟩

def symbolic : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => Scheduled (imagesAt base) env.schedule 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    Scheduled (imagesAt base) env.schedule 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

theorem complete : symbolic.Complete := by
  intro base c env
  obtain ⟨out, run, result⟩ := c.scheduled env
  exact ⟨out, c.trace, run, c.trace_bound, result, c.ownership_events⟩

theorem paired : OwnedTiming symbolic := by
  intro base a b envA envB same profile
  obtain ⟨left, pathA, _⟩ := a.scheduled envA
  obtain ⟨right, pathB, _⟩ := b.scheduled envB
  have sameTrace := Invocation.public_trace same
  rw [← sameTrace] at pathB
  have owned := b.ownership_events
  rw [← sameTrace] at owned
  exact ⟨left, right, a.trace, (a.trace.map profile).sum, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩, a.ownership_events, owned⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ r, ChunkCodePlacement ((imagesAt base).bytes r) ((imagesAt base).address r) c.cpu.mem
  ram : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1

def sailTransfer : PlacedSailTransfer symbolic where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {c} env events out machine =>
    SailRun env.legacy.schedule 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine
  realize := by
    intro base c env events out native rights
    have granted (e : List Access) (seen : e ∈ events) (a : Access) (present : a ∈ e) :
        CallAccess (scopeAt base c.cpu) (memoryEvent a) :=
      rights e seen _ (List.mem_map.mpr ⟨a, present, rfl⟩)
    exact scheduled_transfer_preserves_system native c.code env.placement c.code_held env.ram granted env.board env.initial

namespace p256_mod_pow

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete paired (fun _ _ => 1) (fun timed => timed.1)

end p256_mod_pow

namespace secp256k1_mod_pow

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete paired (fun _ _ => 1) (fun timed => timed.1)

end secp256k1_mod_pow

#print axioms p256_mod_pow.equal
#print axioms secp256k1_mod_pow.equal

end Crypto.P256.ModPow.RISCV64
