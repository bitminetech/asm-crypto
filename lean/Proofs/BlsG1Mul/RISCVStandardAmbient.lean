import Proofs.BlsG1Mul.RISCVStandardAmbientSailPair
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsG1Double (coordinates pointValue onCurve readPoint decode)
open EthLib.Cryptography.Bls (Fp G1)

def nativeInput (s : CPU) : G1 Fp := decode (readPoint s.mem (s.reg 10#5))

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  resources : EntryResources cpu
  canonicalInput : Crypto.BlsG1Neg.Valid (readPoint cpu.mem (cpu.reg 10#5))
  curve : onCurve (nativeInput cpu)

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scopeAt c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scopeAt c.cpu) (event tick s)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ r : Image,
    ChunkCodePlacement ((imagesAt c.cpu).bytes r) ((imagesAt c.cpu).address r) c.cpu.mem
  ram : ∀ addr, (scopeAt c.cpu).protected addr → RAMWindow addr 1

def Execution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
     StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  sp : a.reg 2#5 = b.reg 2#5
  result : a.reg 12#5 = b.reg 12#5
  scalar : a.reg 11#5 = b.reg 11#5
  point : a.reg 10#5 = b.reg 10#5
  link : a.reg 1#5 = b.reg 1#5

theorem caller_input {base : Addr} (c : Call base) :
    pointValue c.cpu.mem (c.cpu.reg 10#5) = coordinates (nativeInput c.cpu) :=
  (Crypto.BlsG1Double.point_value _ _).trans
    (Crypto.BlsG1Double.decode_coordinates _ c.canonicalInput).symm

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := fun c out => AmbientResult c.cpu out (nativeInput c.cpu)
  stepBound := fun _ => traceCount
  scheduled := Execution
  costed := fun c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace ambient
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out,_,machine,_,events,run,_,view,_,platform,_,result,_,count,rights,_⟩ :=
      sail_pair c.cpu c.cpu c.resources c.resources (caller_input c) (caller_input c) c.curve c.curve
        rfl rfl rfl rfl rfl env.schedule env.schedule env.placement env.placement env.ram env.ram
        env.machine env.machine env.board env.board env.initial env.initial
    refine ⟨out,events,⟨machine,run,view,platform⟩,count.le,result,?_⟩
    intro e seen event hit
    obtain ⟨a,access,rfl⟩ := List.mem_map.mp hit
    exact rights e seen a access
  · intro base a b envA envB same _
    obtain ⟨outA,outB,mA,mB,events,runA,runB,viewA,viewB,sysA,sysB,_,_,_,_,_⟩ :=
      sail_pair a.cpu b.cpu a.resources b.resources (caller_input a) (caller_input b) a.curve b.curve
        same.pc same.sp same.result same.scalar same.point envA.schedule envB.schedule
        envA.placement envB.placement envA.ram envB.ram
        envA.machine envB.machine envA.board envB.board envA.initial envB.initial
    exact ⟨outA,outB,events,events.length,⟨⟨mA,runA,viewA,sysA⟩,rfl⟩,⟨⟨mB,runB,viewB,sysB⟩,rfl⟩⟩

#print axioms equal
end ambient
end Crypto.BlsG1Mul.Standard.RISCV64
