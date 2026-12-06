import Proofs.BlsG1AddAffine.RISCVSerial
import Proofs.BlsG1AddAffine.RISCVTranscriptTrace
import Proofs.BlsG1AddAffine.RISCVCount
import Proofs.BlsG1AddAffine.RISCVSchedule
import Proofs.BlsG1AddAffine.RISCVPlatform
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode readPoint)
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
  firstOnCurve : onCurve (decode (readPoint invocation.cpu.mem (layout invocation.cpu).first))
  secondOnCurve : onCurve (decodeAffine (readAffine invocation.cpu.mem (layout invocation.cpu).second))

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
  value : pointValue out.mem (layout c.cpu).destination =
    reference (readPoint c.cpu.mem (layout c.cpu).first) (readAffine c.cpu.mem (layout c.cpu).second)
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
      ((path.frame c.invocation.permissions).2 p away)⟩,rights⟩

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

namespace bls_g1_add_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_,events,path,trace,serialResult⟩ := serial c.invocation
    obtain ⟨out,walk,result,rights⟩ := schedule c env path serialResult
    refine ⟨out,events,walk,(transcript_count trace),result,?_⟩
    intro e place a seen
    obtain ⟨access,mem,rfl⟩ := List.mem_map.mp seen
    exact rights e place access mem
  · intro base a b envA envB same _
    obtain ⟨_,e,pa,ta,ra⟩ := serial a.invocation
    obtain ⟨_,f,pb,tb,rb⟩ := serial b.invocation
    obtain ⟨outA,sa,_,_⟩ := schedule a envA pa ra
    obtain ⟨outB,sb,_,_⟩ := schedule b envB pb rb
    rw [← transcript_public a.invocation b.invocation same ta tb] at sb
    exact ⟨outA,outB,e,e.length,⟨sa,rfl⟩,⟨sb,rfl⟩⟩

#print axioms equal

end bls_g1_add_affine
end Crypto.BlsG1AddAffine.RISCV64
