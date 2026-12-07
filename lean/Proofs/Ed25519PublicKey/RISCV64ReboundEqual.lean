import Proofs.Ed25519PublicKey.RISCV64ReboundComplete
import Proofs.Ed25519PublicKey.RISCV64ReboundSHAAdmission
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PublicKey.RISCV64.Rebound

open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement Access Reg memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (reference outputRegion stackAllocation)

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  seed : Vector UInt8 32
  memory : ReboundLateResources cpu
  expansion : ReboundCallerExpandMemory cpu
  image : RootSHAImageMemory cpu
  aligned : cpu.pc.toNat % 8 = 0
  rights : ScopedPermissions (reboundRVScope cpu) cpu.mem
  seedBytes : ∀ j : Fin 32, cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (reboundRVScope call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (reboundRVScope call.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu

structure Invocation.PubliclyAgrees {base : Addr} (a b : Invocation base) : Prop where
  registers : PublicFlow [0, 2, 10, 11] a.cpu b.cpu
  returnAddress : a.cpu.reg 1#5 = b.cpu.reg 1#5

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  data : ReboundResult call.cpu out call.seed
  shared : ∀ p, (reboundRVScope call.cpu).shared p → out.mem.cells p = call.cpu.mem.cells p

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
  scope := fun {base} call => reboundRVScope call.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => 80000000
  scheduled := scheduled
  costed := fun call env _ events out units => scheduled call env events out ∧ units = events.length
  samePublic := Invocation.PubliclyAgrees

private theorem disjoint {base : Addr} (a : Invocation base) (p : Addr) :
    (reboundRVScope a.cpu).shared p → ¬ (reboundRVScope a.cpu).exclusive p := by
  intro sh ex
  rcases sh with old | sha
  · exact a.memory.geometry.separates p old ex
  · rcases ex with frame | out
    · exact a.image.separateStack p ⟨frame, sha⟩
    · exact a.image.separateOutput p ⟨out, sha⟩

private theorem lift {base : Addr} (a : Invocation base) (env : a.Env) {events serial}
    (tr : BorrowedSailTrace (reboundRVScope a.cpu).protected a.cpu events serial)
    (r : ReboundResult a.cpu serial a.seed) :
    ∃ out, scheduled a env events out ∧ Result a out := by
  obtain ⟨next, out, path, state, agrees, stable⟩ :=
    tr.schedule env.schedule 0 a.cpu (BorrowAgreement.refl _ _) env.machine env.board env.initial
  have regs (r : Reg) : out.reg r = serial.reg r := congrArg (fun regs => (CPU.mk out.pc regs out.mem).reg r) agrees.registers.symm
  have data : fieldAt out (a.cpu.reg 11#5) = fieldAt serial (a.cpu.reg 11#5) :=
    fieldAt_agrees serial out _ (fun j =>
      (agrees.memory _ (.inr (.inr (caller_region_contains_offset _
        a.memory.geometry.outputValid j.val j.isLt)))).symm)
  have shared (p : Addr) (held : (reboundRVScope a.cpu).shared p) : out.mem.cells p = a.cpu.mem.cells p := by
    have noWrite : ((a.cpu.mem.perm p).w && !(a.cpu.mem.perm p).x) = false :=
      Bool.eq_false_iff.mpr (fun write => disjoint a p held (a.rights.write p write))
    exact (agrees.memory p (.inl held)).symm.trans (tr.keepsUnwritable p noWrite)
  exact ⟨out, ⟨next, path, state, stable⟩,
    ⟨⟨data.trans r.output, ⟨(regs _).trans r.abi.stack, agrees.pc.symm.trans r.abi.returns,
      fun i => (regs _).trans (r.abi.regs i)⟩, (regs _).trans r.status⟩, shared⟩⟩

private theorem sameScope {base : Addr} {a b : Invocation base} (h : a.PubliclyAgrees b) :
    reboundRVScope a.cpu = reboundRVScope b.cpu := by
  unfold reboundRVScope reboundRVImage
  rw [h.registers.pc, h.registers.regs 2#5 (by decide), h.registers.regs 10#5 (by decide),
    h.registers.regs 11#5 (by decide)]

private theorem complete : specification.Complete := by
  intro base a env
  obtain ⟨exp⟩ := reboundExpandForRoot a.memory a.expansion a.image a.aligned a.seedBytes a.rights
    env.machine env.board env.initial
  have seed := reboundExpand_seedInput a.cpu a.seed a.memory.geometry a.seedBytes
  obtain ⟨events, _, _, trace, _, r, _, length⟩ := reboundPublicKey_matched a.memory a.memory a.rights a.rights
    ⟨rfl, fun _ _ => rfl⟩ exp exp seed seed a.returnAligned a.returnAligned
  obtain ⟨out, run, verified⟩ := lift a env trace r
  refine ⟨out, events, run, length, verified, ?_⟩
  intro e seen access h
  have mapped : access ∈ e.map memoryEvent := h
  obtain ⟨native, used, rfl⟩ := List.mem_map.mp mapped
  exact trace.accesses a.rights e seen native used

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  have scope := sameScope same
  have basePC := same.registers.pc
  obtain ⟨left⟩ := reboundExpandForRoot a.memory a.expansion a.image a.aligned a.seedBytes a.rights
    envA.machine envA.board envA.initial
  obtain ⟨right⟩ := reboundExpandForRoot b.memory b.expansion b.image b.aligned b.seedBytes b.rights
    envB.machine envB.board envB.initial
  have rhs : ReboundExpandEntry (a.cpu.pc + 880#64) (a.cpu.pc - 3040#64)
      (reboundRVScope a.cpu) (publicKeyExpandEntry b.cpu) b.seed := by
    rw [basePC, scope]; exact right
  have ar := reboundExpand_seedInput a.cpu a.seed a.memory.geometry a.seedBytes
  have br := reboundExpand_seedInput b.cpu b.seed b.memory.geometry b.seedBytes
  obtain ⟨events, _, _, ls, rs, lr, rr, _⟩ := reboundPublicKey_matched a.memory b.memory a.rights
    (scope.symm ▸ b.rights) same.registers left rhs ar br a.returnAligned b.returnAligned
  obtain ⟨outA, runA, _⟩ := lift a envA ls lr
  obtain ⟨outB, runB, _⟩ := lift b envB (scope ▸ rs) rr
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace ed25519_public_key
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun proof => proof.1)
end ed25519_public_key

end Crypto.Ed25519.PublicKey.RISCV64.Rebound
