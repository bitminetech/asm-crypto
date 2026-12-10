import Proofs.BlsG1Add.X86StandardSerialTrace
import Proofs.BlsG1Add.Curve
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (Operation pointRegion pointValue onCurve decode)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (read_field_agree)

structure Call (base : Val) where
  invocation : Invocation base
  curveFirst : onCurve (decode (firstPoint invocation.cpu))
  curveSecond : onCurve (decode (secondPoint invocation.cpu))

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : pointValue (byteView out.mem) (layout c.cpu).destination =
    reference (firstPoint c.cpu) (secondPoint c.cpu)
  pc : out.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem output_agrees {base : Val} (c : Invocation base) {m n : Mem}
    (cells : KeepsBorrowed (scopeAt base c.cpu) m.read n.read) :
    pointValue (byteView n) (layout c.cpu).destination = pointValue (byteView m) (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      Crypto.BlsFp2Mul.fieldValue (byteView n) (p+BitVec.ofNat 64 (48*i.val)) =
        Crypto.BlsFp2Mul.fieldValue (byteView m) (p+BitVec.ofNat 64 (48*i.val)) := by
    let area := slice (pointRegion p) (48*i.val) 48
    have fits : 48*i.val+48 ≤ (pointRegion p).bytes := by change _ ≤ 144; have := i.isLt; omega
    have valid := slice_valid _ _ _ c.outputValid fits (by decide : 0 < 48)
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ valid
    intro addr hit
    have h := cells addr (.inr (.inl (slice_inside _ _ _ c.outputValid fits (by decide) _ hit)))
    simp only [byteView,Arm64.Memory.ofFn,h]
  have zero := read 0
  change Crypto.BlsFp2Mul.fieldValue (byteView n) (p+0#64) =
    Crypto.BlsFp2Mul.fieldValue (byteView m) (p+0#64) at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

private theorem schedule {base : Val} (c : Invocation base) (env : Environment (scopeAt base c.cpu))
    {out : Cpu} {events : List Event} (path : LinkedReplay (family base) c.authority c.cpu events out)
    (serial : SerialResult c out) :
    ∃ final, LinkedSchedule (family base) c.authority env 0 c.cpu events final ∧ Result c final ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem,walk,data⟩ :=
    path.scheduled env c.scopeAuthority (code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at walk
  refine ⟨_,walk,⟨(output_agrees c data).trans serial.answer, serial.pc,serial.sp,
    serial.saved,serial.live,serial.status,path.keeps_platform,?_⟩, path.borrowed_accesses c.scopeAuthority⟩
  intro p held away
  exact (data p held).trans (serial.frame p (fun h => away (.inr h)) (fun h => away (.inl h)))

private theorem wrapper_count (code : List Instr) (s : Cpu) : (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents,List.length_cons,ih]

private theorem leaf_count {base : Val} {c : Invocation base} {op : Operation} {s : Cpu} {events : List Event}
    (known : LeafReplay c op s events) : events.length = (leafCode op).length := by
  cases op with
  | add => exact known.native.event_count
  | sub => exact known.native.event_count
  | mul =>
    rw [known.native.2]
    have len (ops : List Instr) (q : Cpu) :
        (Crypto.BlsFpMul.X86_64.StandardCall.observe ops q).length = ops.length := by
      induction ops generalizing q with
      | nil => rfl
      | cons i tail ih => simp only [Crypto.BlsFpMul.X86_64.StandardCall.observe,List.length_cons,ih]
    exact len _ _

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length+1+(leafCode stage.operation).length+stageCount rest

private theorem stage_count {base : Val} {c : Invocation base} {plan : List (Stage × Nat)} {s out : Cpu}
    {events : List Event} (walk : StagesWalk c plan s events out) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ head _ ih =>
    obtain ⟨x,y,_,len,_,_,_,leaf,rfl⟩ := head.fragments
    simp only [stageCount,List.length_append,len,leaf_count leaf,ih]

private theorem select_count (s : Cpu) (n : Nat) : (loopTrace s n).length = n * checkedLoop.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ k ih => simp only [loopTrace,List.length_append,wrapper_count,ih,Nat.succ_mul]

private def traceBound := capture.length+stageCount sites+doubleArgs.length+1+BlsG1Double.Standard.X86_64.traceBound+
  selectArgs.length+1+selectorEnter.length+(Probe.body .sameS).length+(Probe.body .sameU).length+
  (Probe.body .secondZero).length+(Probe.body .firstZero).length+materialize.length+
  18 * checkedLoop.length+selectorRelease.length+resultCopy.length+release.length

private theorem transcript_count {base : Val} {c : Invocation base} {out : Cpu} {events : List Event}
    (trace : Transcript c out events) : events.length = traceBound := by
  obtain ⟨_,_,_,_,early,_,_,_,_,_,_,rfl⟩ := trace.parts
  obtain ⟨_,_,_,_,_,_,_,_,stages,_,_,_,_,child,_,_,rfl,rfl,rfl⟩ := early.stages
  simp only [traceBound,selectorTrace,probesTrace,select_count,List.length_append,List.length_singleton,wrapper_count,
    stage_count stages,BlsG1Double.Standard.X86_64.transcript_count child]
  omega

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {base} c => Environment (scopeAt base c.invocation.cpu)
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.invocation.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.invocation
  stepBound := fun _ => traceBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.invocation.authority env 0 c.invocation.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.invocation.authority env 0 c.invocation.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.invocation.cpu b.invocation.cpu

namespace bls_g1_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_,events,path,trace,serialResult⟩ := serial c.invocation
    obtain ⟨out,walk,result,rights⟩ := schedule c.invocation env path serialResult
    exact ⟨out,events,walk,(transcript_count trace).le,result,
      fun e member a hit => (List.mem_singleton.mp hit).symm ▸ rights e member⟩
  · intro base a b envA envB same _
    obtain ⟨_,e,pa,ta,ra⟩ := serial a.invocation
    obtain ⟨_,f,pb,tb,rb⟩ := serial b.invocation
    obtain ⟨outA,sa,_,_⟩ := schedule a.invocation envA pa ra
    obtain ⟨outB,sb,_,_⟩ := schedule b.invocation envB pb rb
    rw [← serial_public a.invocation b.invocation same ta tb] at sb
    exact ⟨outA,outB,e,e.length,⟨sa,rfl⟩,⟨sb,rfl⟩⟩

#print axioms equal

end bls_g1_add
end Crypto.BlsG1Add.Standard.X86_64
