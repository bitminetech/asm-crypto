import Proofs.Ed25519Expand.RISCV64Finish
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Reference.Ed25519ExpandRFC (reference)
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.SHA512OneShot.RISCV64 (CallABIResult schedule_observed)

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule call.memory.scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess call.memory.scope (event tick state)

structure Invocation.PubliclyAgrees {base : Addr} (a b : Invocation base) : Prop where
  registers : PublicFlow [0, 2, 10, 11] a.cpu b.cpu
  returnAddress : a.cpu.reg 1#5 = b.cpu.reg 1#5

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  abi : CallABIResult c.cpu out
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  scalar : ∀ i : Fin 32, out.mem.read8 (c.cpu.reg 11#5 + BitVec.ofNat 64 i.val) =
    (reference c.seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, out.mem.read8 (c.cpu.reg 11#5 + BitVec.ofNat 64 (32 + i.val)) =
    (reference c.seed).2[i.val].toBitVec
  shared : ∀ p, c.memory.scope.shared p → out.mem.cells p = c.cpu.mem.cells p

def Scheduled {base : Addr} (c : Invocation base) (env : c.Env) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    c.machine c.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree c.machine next

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Unit
  scope := fun call => call.memory.scope
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := NativeResult
  stepBound _ := 45232
  scheduled := Scheduled
  costed := fun call env _ events out cost => Scheduled call env events out ∧ cost = events.length ∧ cost ≤ 45232
  samePublic := Invocation.PubliclyAgrees

theorem paired {base : Addr} {a b : Invocation base} (same : a.PubliclyAgrees b) :
    ∃ events outA outB, BorrowedSailTrace a.memory.scope.protected a.view events outA ∧
      BorrowedSailTrace b.memory.scope.protected b.view events outB ∧
      FullExpansionResult a.view outA a.seed ∧ FullExpansionResult b.view outB b.seed ∧ events.length ≤ 45232 := by
  have mem : a.memory = b.memory := by
    unfold Invocation.memory memory
    have sp : a.cpu.reg 2#5 = b.cpu.reg 2#5 := same.registers.regs 2 (by decide)
    have src : a.cpu.reg 10#5 = b.cpu.reg 10#5 := same.registers.regs 10 (by decide)
    have dst : a.cpu.reg 11#5 = b.cpu.reg 11#5 := same.registers.regs 11 (by decide)
    rw [sp, src, dst]
  obtain ⟨startA⟩ := a.rebound
  obtain ⟨startB⟩ := b.rebound
  have startB' : ReboundExpandEntry base (shaBase base) a.memory.scope b.view b.seed :=
    (congrArg Memory.scope mem).symm ▸ startB
  obtain ⟨events, u, v, pathA, pathB, resultA, resultB, count⟩ :=
    fullReboundExpand_matched startA startB' ⟨same.registers.pc, same.registers.regs⟩ a.encoding b.encoding
      a.outputApart b.outputApart a.returnAligned b.returnAligned
  exact ⟨events, u, v, pathA, (congrArg Memory.scope mem) ▸ pathB, resultA, resultB, count⟩

theorem lift_native {base : Addr} (c : Invocation base) (env : c.Env)
    {events serial} (path : BorrowedSailTrace c.memory.scope.protected c.view events serial)
    (result : FullExpansionResult c.view serial c.seed) :
    ∃ out, Scheduled c env events out ∧ NativeResult c out := by
  obtain ⟨next, out, run, state, same, system, shared⟩ :=
    schedule_observed c.memory.stable c.scoped path env.schedule 0 c.cpu
      (BorrowAgreement.refl _ _) c.grants c.machine c.board c.agreement
  have eqReg (r : Reg) : out.reg r = serial.reg r := by
    unfold CPU.reg
    rw [same.registers]
    rfl
  have byte (i : Nat) (h : i < 64) :
      out.mem.read8 (c.cpu.reg 11#5 + BitVec.ofNat 64 i) =
        serial.mem.read8 (c.cpu.reg 11#5 + BitVec.ofNat 64 i) := by
    have inside := caller_region_contains_offset c.memory.output c.layout.outputValid i h
    have projected := read8_of_cell _ (same.memory _ (.inr (.inl inside))).symm
    simpa [Crypto.SHA512OneShot.RISCV64.policyView, Crypto.SHA512OneShot.memoryView,
      Arm64.Memory.read8, Arm64.Memory.ofFn] using projected
  exact ⟨out, ⟨next, run, state, system⟩, ⟨⟨(eqReg _).trans result.abi.stack,
    same.pc.symm.trans result.abi.returns, (eqReg _).trans result.abi.status,
    fun i => (eqReg _).trans (result.abi.saved i)⟩,
    fun r platform => (eqReg r).trans (result.platform r platform),
    fun i => (byte i.val (by have := i.isLt; omega)).trans (result.scalar i),
    fun i => (byte (32 + i.val) (by have := i.isLt; omega)).trans (result.noncePrefix i),
    fun p h => shared p h (c.memory.noSharedWrite c.layout p h)⟩⟩

private theorem complete : specification.Complete := by
  intro base call env
  have same : call.PubliclyAgrees call := ⟨⟨rfl, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨events, _, _, path, _, result, _, count⟩ := paired same
  obtain ⟨out, run, native⟩ := lift_native call env path result
  refine ⟨out, events, run, count, native, ?_⟩
  intro e found access member
  obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp (show access ∈ e.map memoryEvent from member)
  exact path.accesses (call.scoped call.cpu.mem) e found native inStep

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, _, _, left, right, resultA, resultB, count⟩ := paired same
  obtain ⟨outA, runA, _⟩ := lift_native a envA left resultA
  obtain ⟨outB, runB, _⟩ := lift_native b envB right resultB
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl, count⟩, ⟨runB, rfl, count⟩⟩

namespace ed25519_expand

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end ed25519_expand
end Crypto.Ed25519.Expand.RISCV64
