import Proofs.BlsG2Add.RISCVSchedule
import Proofs.BlsG2Add.RISCVTrace
import Proofs.BlsG2Add.RISCVPlatform
import Proofs.BlsG2Add.RISCVOriginal
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsG2Double (pointRegion pointValue readPoint)
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)

structure Caller.Environment {base : Addr} (c : Caller base) where
  schedule : MemorySchedule (scopeAt c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt c.cpu)

def SailExecution {base : Addr} (c : Caller base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

def SerialFrame {base : Addr} (c : Caller base) (events : List (List Access)) : Prop :=
  ∃ serial, Path c.cpu c.cpu events serial ∧
    pointValue serial.mem (layout c.cpu).destination = reference (initialPoint c.cpu false) (initialPoint c.cpu true) ∧
    ReturnFacts c.cpu serial ∧ serial.reg 10#5 = 0#64 ∧
    (serial.reg 3 = c.cpu.reg 3 ∧ serial.reg 4 = c.cpu.reg 4) ∧
    ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

def Execution {base : Addr} (c : Caller base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution c env events out ∧ SerialFrame c events

structure Result {base : Addr} (c : Resources base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (initialPoint c.cpu false) (initialPoint c.cpu true)
  caller : ReturnFacts c.cpu out
  status : out.reg 10#5 = 0#64
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Addr} (c : Resources base) {s t : CPU}
    (holds : BorrowAgreement (scopeAt c.cpu).protected s t) :
    pointValue t.mem (layout c.cpu).destination = pointValue s.mem (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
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

private theorem view_point (scope : BorrowScope) (s : CPU) (p : Addr) :
    pointValue (view scope s).mem p = pointValue s.mem p := by
  simp only [pointValue, readFp2, readWords, view_mem, restricted_read64]

private theorem view_input (scope : BorrowScope) (s : CPU) (p : Addr) :
    readPoint (view scope s).mem p = readPoint s.mem p := by
  simp only [readPoint, readFp2, readWords, view_mem, restricted_read64]

private theorem execute {base : Addr} (c : Caller base) (env : c.Environment) :
    ∃ final events localResult, Execution c env events final ∧ Result c.toResources final ∧
      CallRoute (clip c) localResult events ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  let localCall := clip c
  obtain ⟨localOut, events, path, transcript, serialResult⟩ := native_call localCall
  have rights := path.borrowed_accesses localCall.permissions
  have initial : localCall.cpu = view (scopeAt c.cpu) c.cpu := rfl
  obtain ⟨physical, raw, viewed, unchanged⟩ := path.restore initial
  have placed : ∀ id : Image, id.addr localCall.cpu = id.addr c.cpu := by intro id; cases id <;> rfl
  have physicalPath : Path c.cpu c.cpu events physical := raw.rebase placed
  have localValue := serialResult.value
  change pointValue localOut.mem (layout c.cpu).destination =
    reference (initialPoint localCall.cpu false) (initialPoint localCall.cpu true) at localValue
  rw [viewed, view_point, initial] at localValue
  simp only [initialPoint, view_input] at localValue
  have status := serialResult.status
  rw [viewed] at status
  have physicalStatus : physical.reg 10#5 = 0#64 := status
  have localABI := serialResult.caller
  rw [viewed] at localABI
  have serialABI : ReturnFacts c.cpu physical := ⟨localABI.pc, localABI.sp, localABI.saved⟩
  have physicalPlatform : physical.reg 3 = c.cpu.reg 3 ∧ physical.reg 4 = c.cpu.reg 4 :=
    ⟨physicalPath.platform c.placed _ (.inl rfl), physicalPath.platform c.placed _ (.inr rfl)⟩
  obtain ⟨actual, walk, agreement⟩ := physicalPath.scheduled env.schedule 0 c.placed env.placement.held
    (BorrowAgreement.refl _ _) rights
  obtain ⟨machine, sail, stateAgreement, system⟩ := walk.to_sail env.placement rights env.board env.initial
  have reg (r : Reg) : actual.reg r = physical.reg r := by simp only [CPU.reg, agreement.registers]
  refine ⟨actual, events, localOut, ⟨⟨machine, sail, stateAgreement, system⟩, physical, physicalPath,
    localValue, serialABI, physicalStatus, physicalPlatform, unchanged⟩, ?_, transcript, rights⟩
  exact ⟨(output_agrees c.toResources agreement).trans localValue,
    ⟨agreement.pc.symm.trans serialABI.pc, (reg _).trans serialABI.sp,
      fun i => (reg _).trans (serialABI.saved i)⟩, (reg _).trans physicalStatus,
    ⟨(reg _).trans physicalPlatform.1, (reg _).trans physicalPlatform.2⟩,
    fun p grant away => (agreement.memory p grant).symm.trans (unchanged p away)⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.toResources
  stepBound := fun _ => traceBound
  scheduled := fun c env events out => Execution c env events out
  costed := fun c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g2_add
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, _, walk, result, trace, rights⟩ := execute c env
    refine ⟨out, events, walk, (route_count trace).le, result, ?_⟩
    intro e place a seen
    obtain ⟨access, member, rfl⟩ := List.mem_map.mp seen
    exact rights e place access member
  · intro base a b envA envB same _
    obtain ⟨outA, e, _, walkA, _, ta, _⟩ := execute a envA
    obtain ⟨outB, f, _, walkB, _, tb, _⟩ := execute b envB
    change SamePublic a.cpu b.cpu at same
    have localPublic : SamePublic (clip a).cpu (clip b).cpu :=
      ⟨same.pc, same.sp, same.first, same.second, same.output, same.link⟩
    rw [← call_public (clip a) (clip b) localPublic ta tb] at walkB
    exact ⟨outA, outB, e, e.length, ⟨walkA, rfl⟩, ⟨walkB, rfl⟩⟩

#print axioms equal

end bls_g2_add
end Crypto.BlsG2Add.RISCV64
