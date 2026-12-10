import Proofs.BlsG1Add.RISCVStandardSerialTrace
import Proofs.BlsG1Add.Curve
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (read_field_agree)

structure Call (base : Addr) where
  invocation : Invocation base
  curveFirst : onCurve (decode (firstPoint invocation.cpu))
  curveSecond : onCurve (decode (secondPoint invocation.cpu))

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scopeAt c.invocation.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt c.invocation.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.invocation.cpu
  placement : SailPlacement c.invocation.cpu (scopeAt c.invocation.cpu)

def Execution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.invocation.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu)
  caller : BlsG1Double.RISCV64.ReturnFacts c.cpu out
  status : out.reg 10#5 = 0#64
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Addr} (c : Invocation base) {s t : CPU}
    (holds : BorrowAgreement (scopeAt c.cpu).protected s t) :
    pointValue t.mem (layout c.cpu).destination = pointValue s.mem (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      Crypto.BlsFp2Mul.fieldValue t.mem (p+BitVec.ofNat 64 (48 * i.val)) =
        Crypto.BlsFp2Mul.fieldValue s.mem (p+BitVec.ofNat 64 (48 * i.val)) := by
    let region := slice (pointRegion p) (48 * i.val) 48
    have fit : 48 * i.val + 48 ≤ (pointRegion p).bytes := by change _ ≤ 144; have := i.isLt; omega
    have word := slice_valid _ _ _ c.outputValid fit (by decide : 0 < 48)
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ word
    intro addr hit
    exact (holds.memory addr (.inr (.inl (slice_inside _ _ _ c.outputValid fit (by decide) _ hit)))).symm
  have zero := read 0
  change Crypto.BlsFp2Mul.fieldValue t.mem (p+0#64) = Crypto.BlsFp2Mul.fieldValue s.mem (p+0#64) at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

private theorem schedule {base : Addr} (c : Call base) (env : c.Environment)
    {out : CPU} {events : List (List Access)} (path : Path c.invocation.cpu c.invocation.cpu events out)
    (serial : SerialResult c.invocation out) :
    ∃ final, Execution c env events final ∧ Result c.invocation final ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.invocation.cpu) (memoryEvent a) := by
  have rights := path.borrowed_accesses c.invocation.permissions
  obtain ⟨actual,walk,agreement⟩ := path.scheduled env.schedule 0 c.invocation.placed env.placement.held
    (BorrowAgreement.refl _ _) rights
  obtain ⟨machine,sail,view,system⟩ := walk.to_sail env.placement rights env.board env.initial
  have reg (r : Reg) : actual.reg r = out.reg r := by simp only [CPU.reg,agreement.registers]
  exact ⟨actual,⟨machine,sail,view,system⟩,⟨(output_agrees c.invocation agreement).trans serial.value,
    ⟨agreement.pc.symm.trans serial.caller.pc,(reg _).trans serial.caller.sp,
      fun i => (reg _).trans (serial.caller.saved i)⟩,
    (reg _).trans serial.status,
    ⟨(reg _).trans (path.platform c.invocation.placed _ (.inl rfl)),
      (reg _).trans (path.platform c.invocation.placed _ (.inr rfl))⟩,
    fun p grant away => (agreement.memory p grant).symm.trans
      (serial.frame p (fun h => away (.inr h)) (fun h => away (.inl h)))⟩,rights⟩

private def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,site) :: rest => (transfer stage site).length+(leafCode stage.operation).length+stageCount rest

private theorem stage_count {s t initial : CPU} {plan : List (Stage × Nat)} {events : List (List Access)}
    (walk : StagesWalk initial plan s events t) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_append, siteEvents, observations_length, stageCount, ih]

private theorem scan_count (comparison : Bool) (s : CPU) (n : Nat) :
    (scanTrace comparison s n).length = n*(scanCode comparison).length := by
  induction n with
  | zero => simp [scanTrace]
  | succ n ih => simp only [scanTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem fill_count (s : CPU) (n : Nat) : (fillTrace s n).length = n*fillCode.length := by
  induction n with
  | zero => simp [fillTrace]
  | succ n ih => simp only [fillTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem loop_count (s : CPU) (n : Nat) : (loopTrace s n).length = n * iterationCode.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ n ih => simp only [loopTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private def probeCount (p : Probe) := p.setup.length+6*(scanCode p.compare).length+p.finish.length

private def traceBound := capture.length+stageCount sites+enterDoubleCode.length+
  BlsG1Double.Standard.RISCV64.traceBound+enterSelectCode.length+selectorEntryCode.length+
  (probeCount .sameS+probeCount .sameU+probeCount .secondZero+probeCount .firstZero+
    setupFill.length+6*fillCode.length+setupLoop.length+18 * iterationCode.length+selectorReturn.length)+
  resultCopySetup.length+18*BlsFp12Conjugate.RISCV64.copyLoop.length+release.length

private theorem transcript_count {base : Addr} {c : Invocation base} {out : CPU} {events : List (List Access)}
    (trace : Transcript c out events) : events.length = traceBound := by
  obtain ⟨_,_,_,_,front,_,_,_,_,_,_,rfl⟩ := trace.parts
  obtain ⟨_, _, _, _, _, _, _, stages, _, _, _, _, child, _, _, rfl⟩ := front.stages
  have copied (s : CPU) (n : Nat) :
      (BlsFp12Conjugate.RISCV64.loopObservations s n).length = n*BlsFp12Conjugate.RISCV64.copyLoop.length := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [BlsFp12Conjugate.RISCV64.loopObservations,List.length_append,observations_length,
        ih,Nat.succ_mul]
  simp only [traceBound,resultCopyTrace,copied,selectTrace, prepTrace, scanTraceAll, probeTrace, probeCount, List.length_append,
    observations_length, aesOps, List.length_map, stage_count stages, BlsG1Double.Standard.RISCV64.transcript_count child,
    scan_count, fill_count, loop_count]
  omega

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt c.invocation.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.invocation
  stepBound := fun _ => traceBound
  scheduled := fun c env events out => Execution c env events out
  costed := fun c env _ events out cost => Execution c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.invocation.cpu b.invocation.cpu

namespace bls_g1_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_,events,path,trace,serialResult⟩ := serial c.invocation
    obtain ⟨out,walk,result,rights⟩ := schedule c env path serialResult
    refine ⟨out,events,walk,(transcript_count trace).le,result,?_⟩
    intro e place a seen
    obtain ⟨access,mem,rfl⟩ := List.mem_map.mp seen
    exact rights e place access mem
  · intro base a b envA envB same _
    obtain ⟨_,e,pa,ta,ra⟩ := serial a.invocation
    obtain ⟨_,f,pb,tb,rb⟩ := serial b.invocation
    obtain ⟨outA,sa,_,_⟩ := schedule a envA pa ra
    obtain ⟨outB,sb,_,_⟩ := schedule b envB pb rb
    rw [← serial_public a.invocation b.invocation same ta tb] at sb
    exact ⟨outA,outB,e,e.length,⟨sa,rfl⟩,⟨sb,rfl⟩⟩

#print axioms equal

end bls_g1_add
end Crypto.BlsG1Add.Standard.RISCV64
