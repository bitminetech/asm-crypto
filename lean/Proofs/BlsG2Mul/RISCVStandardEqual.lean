import Proofs.BlsG2Mul.RISCVStandardOriginal
import Proofs.BlsG2Mul.RISCVStandardAmbientSchedule
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.Standard.RISCV64

open Crypto.BlsG2Double (pointRegion pointValue readPoint)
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
    pointValue serial.mem (output c.cpu) = BlsG2Double.coordinates (reference (inputScalar c.cpu) (inputPoint c.cpu)) ∧
    ReturnFacts c.cpu serial ∧ serial.reg 10#5 = 0#64 ∧
    (serial.reg 3 = c.cpu.reg 3 ∧ serial.reg 4 = c.cpu.reg 4) ∧
    ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

def Execution {base : Addr} (c : Resources base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution c env events out ∧ SerialFrame c events

structure Result {base : Addr} (c : Resources base) (out : CPU) : Prop where
  value : pointValue out.mem (output c.cpu) = BlsG2Double.coordinates (reference (inputScalar c.cpu) (inputPoint c.cpu))
  projective : BlsG2Double.onCurve (inputPoint c.cpu) →
    agrees (inputScalar c.cpu) (inputPoint c.cpu) (BlsG2Double.decode (readPoint out.mem (output c.cpu)))
  caller : ReturnFacts c.cpu out
  status : out.reg 10#5 = 0#64
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Addr} (c : Resources base) {s t : CPU}
    (holds : BorrowAgreement (scopeAt c.cpu).protected s t) :
    pointValue t.mem (output c.cpu) = pointValue s.mem (output c.cpu) := by
  let p := (output c.cpu)
  have read (i : Fin 3) :
      (readFp2 t.mem (p + BitVec.ofNat 64 ((96 : Nat) * (i : Nat)))).values =
      (readFp2 s.mem (p + BitVec.ofNat 64 ((96 : Nat) * (i : Nat)))).values := by
    have fit : (96 : Nat) * (i : Nat)+96 ≤ (pointRegion p).bytes := by change _ ≤ 288; have := i.isLt; omega
    have pair := slice_valid _ _ _ c.outputValid fit (by decide : 0 < 96)
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ pair
    intro addr hit
    exact (holds.memory addr (.inr (.inl (slice_inside _ _ _ c.outputValid fit (by decide) _ hit)))).symm
  have zero := read 0
  change (readFp2 t.mem (p + 0#64)).values = (readFp2 s.mem (p + 0#64)).values at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

private theorem view_point (sc : BorrowScope) (s : CPU) (p : Addr) :
    pointValue (view sc s).mem p = pointValue s.mem p := point_view sc s.mem p

private theorem view_scalar (sc : BorrowScope) (s : CPU) :
    inputScalar (view sc s) = inputScalar s := by
  simp only [inputScalar,readLimbs,view_mem,restricted_read64]
  rfl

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
  have localValue := serialResult.value
  change pointValue localOut.mem (output c.cpu) =
    BlsG2Double.coordinates (reference (inputScalar localCall.cpu) (inputPoint localCall.cpu)) at localValue
  rw [viewed,view_point,initial,view_scalar,view_input] at localValue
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
    localValue, serialABI, physicalStatus, physicalPlatform, unchanged⟩, ?_, transcript, rights⟩
  have result : Holds actual.mem (output c.cpu) (reference (inputScalar c.cpu) (inputPoint c.cpu)) :=
    (output_agrees c agreement).trans localValue
  have projective (onCurve : BlsG2Double.onCurve (inputPoint c.cpu)) :
      agrees (inputScalar c.cpu) (inputPoint c.cpu) (BlsG2Double.decode (readPoint actual.mem (output c.cpu))) := by
    rw [result.decode_eq]
    exact reference_projective_all _ _ (readLimbs c.cpu.mem (scalarPtr c.cpu)).value_lt onCurve
  exact ⟨result,projective,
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

namespace bls_g2_mul
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, _, walk, result, trace, rights⟩ := execute c env
    refine ⟨out, events, walk, (call_count trace).le, result, ?_⟩
    intro e place a seen
    obtain ⟨access, member, rfl⟩ := List.mem_map.mp seen
    exact rights e place access member
  · intro base a b envA envB same _
    obtain ⟨outA, e, _, walkA, _, ta, _⟩ := execute a envA
    obtain ⟨outB, f, _, walkB, _, tb, _⟩ := execute b envB
    change Same a.cpu b.cpu at same
    have localPublic : Same (clip a).cpu (clip b).cpu :=
      ⟨same.pc,same.stack,same.src,same.key,same.dst,same.link⟩
    rw [← call_events ta tb localPublic] at walkB
    exact ⟨outA, outB, e, e.length, ⟨walkA, rfl⟩, ⟨walkB, rfl⟩⟩

#print axioms equal

end bls_g2_mul
end Crypto.BlsG2Mul.Standard.RISCV64
