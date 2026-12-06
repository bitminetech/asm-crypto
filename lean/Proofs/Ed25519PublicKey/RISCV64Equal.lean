import Proofs.Ed25519PublicKey.RISCV64CallerEqual
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Poly1305.RISCV64 (PublicFlow)

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  seed : Vector UInt8 32
  memory : PublicKeyCallerMemory cpu
  seedBytes : ∀ j : Fin 32, cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (publicKeyScope call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (publicKeyScope call.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu

structure Invocation.PubliclyAgrees {base : Addr} (a b : Invocation base) : Prop where
  registers : PublicFlow [0, 2, 10, 11] a.cpu b.cpu
  returnAddress : a.cpu.reg 1#5 = b.cpu.reg 1#5

private def scheduled {base : Addr} (call : Invocation base) (env : call.Env)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
      env.machine call.cpu events next out ∧
    StateAgrees next out ∧ SystemRegistersAgree env.machine next

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Unit
  scope := fun {base} call => publicKeyScope call.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun call out => ScheduledPublicKeyResult call.cpu out call.seed
  stepBound := fun _ => publicKeyInstructionBound
  scheduled := scheduled
  costed := fun call env _ events out units => scheduled call env events out ∧ units = events.length
  samePublic := Invocation.PubliclyAgrees

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨p⟩ := publicKeyCaller_tracePlacement call.memory call.seedBytes call.returnAligned
  obtain ⟨events, trace, _, count⟩ := publicKey_sailTracePublic_count p p call.memory.rights call.memory.rights
    ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨next, out, run, agrees, system, result⟩ := liftCheckedCaller p call.memory.geometry
    call.memory.rights env.schedule env.machine env.board env.initial trace
  refine ⟨out, events, ⟨next, run, agrees, system⟩, count, result, ?_⟩
  intro e found access member
  have mapped : access ∈ e.map memoryEvent := member
  obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp mapped
  exact trace.accesses call.memory.rights e found native inStep

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨p⟩ := publicKeyCaller_tracePlacement a.memory a.seedBytes a.returnAligned
  obtain ⟨q⟩ := publicKeyCaller_tracePlacement b.memory b.seedBytes b.returnAligned
  obtain ⟨events, left, right, _⟩ := publicKey_sailTracePublic_count p q a.memory.rights b.memory.rights same.registers
  obtain ⟨m, outA, runA, agreesA, systemA, _⟩ := liftCheckedCaller p a.memory.geometry a.memory.rights
    envA.schedule envA.machine envA.board envA.initial left
  obtain ⟨n, outB, runB, agreesB, systemB, _⟩ := liftCheckedCaller q b.memory.geometry b.memory.rights
    envB.schedule envB.machine envB.board envB.initial right
  exact ⟨outA, outB, events, events.length, ⟨⟨m, runA, agreesA, systemA⟩, rfl⟩,
    ⟨⟨n, runB, agreesB, systemB⟩, rfl⟩⟩

namespace ed25519_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end ed25519_public_key

end Crypto.Ed25519.PublicKey.RISCV64
