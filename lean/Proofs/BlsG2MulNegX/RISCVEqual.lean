import Proofs.BlsG2MulNegX.RISCVSerial
import Proofs.BlsG2MulNegX.RISCVPlatform
import Proofs.BlsG2MulNegX.RISCVAmbientSchedule
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.RISCV64

open Crypto.BlsG2Double (pointRegion pointValue readPoint)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Mul.Standard.RISCV64 (read_view point_view restore_replay)
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)

structure Resources.Environment {base : Addr} (c : Resources base) where
  schedule : MemorySchedule (scopeAt c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : ∀ r : FullImage,
    ChunkCodePlacement ((linkedAt c.cpu).bytes r) ((linkedAt c.cpu).address r) c.cpu.mem
  ram : ∀ p, (scopeAt c.cpu).protected p → RAMWindow p 1

def SailExecution {base : Addr} (c : Resources base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

def SerialFrame {base : Addr} (c : Resources base) (events : List (List Access)) : Prop :=
  ∃ serial, Replay (linkedAt c.cpu) c.cpu events serial ∧
    Holds serial.mem (pos c.cpu) (positive (inputPoint c.cpu)) ∧
    Holds serial.mem (neg c.cpu) (negative (inputPoint c.cpu)) ∧
    ReturnFacts c.cpu serial ∧ serial.reg 10#5 = 0#64 ∧
    (serial.reg 3 = c.cpu.reg 3 ∧ serial.reg 4 = c.cpu.reg 4) ∧
    ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

def Execution {base : Addr} (c : Resources base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution c env events out ∧ SerialFrame c events

structure Result {base : Addr} (c : Resources base) (out : CPU) : Prop where
  plus : Holds out.mem (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds out.mem (neg c.cpu) (negative (inputPoint c.cpu))
  projective : BlsG2Double.onCurve (inputPoint c.cpu) →
    agrees (inputPoint c.cpu) (BlsG2Double.decode (readPoint out.mem (pos c.cpu)))
      (BlsG2Double.decode (readPoint out.mem (neg c.cpu)))
  caller : ReturnFacts c.cpu out
  status : out.reg 10#5 = 0#64
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem view_point (sc : BorrowScope) (s : CPU) (p : Addr) :
    pointValue (view sc s).mem p = pointValue s.mem p := point_view sc s.mem p

private theorem view_input (sc : BorrowScope) (s : CPU) :
    inputPoint (view sc s) = inputPoint s := by
  unfold inputPoint
  exact congrArg BlsG2Double.decode (read_view sc s.mem (point s))

private theorem execute {base : Addr} (c : Resources base) (env : c.Environment) :
    ∃ final events localResult, Execution c env events final ∧ Result c final ∧
      CallRoute (clip c) localResult events ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  let localCall := clip c
  obtain ⟨localOut, events, path, transcript, serialResult⟩ := native_call localCall
  have rights := path.borrowed_accesses localCall.permissions
  have initial : localCall.cpu = view (scopeAt c.cpu) c.cpu := rfl
  obtain ⟨physical, raw, viewed, unchanged⟩ := restore_replay (scope := scopeAt c.cpu) path c.cpu initial
  have physicalPath : Replay (linkedAt c.cpu) c.cpu events physical := by
    rw [initial,linked_at_view] at raw
    exact raw
  have plus := serialResult.plus
  have minus := serialResult.minus
  change pointValue localOut.mem (pos c.cpu) =
    BlsG2Double.coordinates (positive (inputPoint localCall.cpu)) at plus
  change pointValue localOut.mem (neg c.cpu) =
    BlsG2Double.coordinates (negative (inputPoint localCall.cpu)) at minus
  rw [viewed,view_point,initial,view_input] at plus minus
  have status := serialResult.status
  rw [viewed] at status
  have physicalStatus : physical.reg 10#5 = 0#64 := status
  have localABI := serialResult.caller
  rw [viewed] at localABI
  have serialABI : ReturnFacts c.cpu physical := ⟨localABI.pc, localABI.sp, localABI.saved⟩
  have physicalPlatform : physical.reg 3 = c.cpu.reg 3 ∧ physical.reg 4 = c.cpu.reg 4 :=
    ⟨replay_platform _ _ _ physicalPath c.placed.loaded _ (.inl rfl),
      replay_platform _ _ _ physicalPath c.placed.loaded _ (.inr rfl)⟩
  obtain ⟨actual,machine,_,agreement,sail,stateAgreement,system⟩ :=
    ambient_sail_schedule c.cpu physical c.codeValid physicalPath rights c.placed.loaded env.placement env.ram
      env.schedule env.board env.initial
  have reg (r : Reg) : actual.reg r = physical.reg r := by simp only [CPU.reg, agreement.registers]
  refine ⟨actual, events, localOut, ⟨⟨machine, sail, stateAgreement, system⟩, physical, physicalPath,
    plus, minus, serialABI, physicalStatus, physicalPlatform, unchanged⟩, ?_, transcript, rights⟩
  have a : Holds physical.mem (pos c.cpu) (positive (inputPoint c.cpu)) := plus
  have b : Holds physical.mem (neg c.cpu) (negative (inputPoint c.cpu)) := minus
  have positiveOut : Holds actual.mem (pos c.cpu) (positive (inputPoint c.cpu)) :=
    a.preserve (c.destValid .pos) (fun p hp => (agreement.memory p (.inr ⟨.pos,hp⟩)).symm)
  have negativeOut : Holds actual.mem (neg c.cpu) (negative (inputPoint c.cpu)) :=
    b.preserve (c.destValid .neg) (fun p hp => (agreement.memory p (.inr ⟨.neg,hp⟩)).symm)
  exact ⟨positiveOut,negativeOut,(fun h => signed_result h positiveOut negativeOut),
    ⟨agreement.pc.symm.trans serialABI.pc, (reg _).trans serialABI.sp,
      fun i => (reg _).trans (serialABI.saved i)⟩, (reg _).trans physicalStatus,
    ⟨(reg _).trans physicalPlatform.1, (reg _).trans physicalPlatform.2⟩,
    fun p grant away => (agreement.memory p grant).symm.trans (unchanged p away)⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c
  stepBound := fun _ => stepsBound
  scheduled := fun c env events out => Execution c env events out
  costed := fun c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic a b := Same a.cpu b.cpu

namespace bls_g2_mul_neg_x
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, _, walk, result, trace, rights⟩ := execute c env
    refine ⟨out, events, walk, (call_count trace), result, ?_⟩
    intro e place a seen
    obtain ⟨access, member, rfl⟩ := List.mem_map.mp seen
    exact rights e place access member
  · intro base a b envA envB same _
    obtain ⟨outA, e, _, walkA, _, ta, _⟩ := execute a envA
    obtain ⟨outB, f, _, walkB, _, tb, _⟩ := execute b envB
    change Same a.cpu b.cpu at same
    have localPublic : Same (clip a).cpu (clip b).cpu :=
      ⟨same.pc,same.stack,same.src,same.dst,same.out,same.link⟩
    rw [← call_events ta tb localPublic] at walkB
    exact ⟨outA, outB, e, e.length, ⟨walkA, rfl⟩, ⟨walkB, rfl⟩⟩

#print axioms equal

end bls_g2_mul_neg_x
end Crypto.BlsG2MulNegX.RISCV64
