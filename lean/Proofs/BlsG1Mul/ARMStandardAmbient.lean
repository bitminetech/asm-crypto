import Proofs.BlsG1Mul.ARMLocalSchedule

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped view_reg view_mem)
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open EthLib.Cryptography.Bls (G1)

structure AmbientCall (base : Word) where
  cpu : State
  pc : cpu.pc = base
  loaded : (program base).CodeLoaded cpu.mem
  live : cpu.status = .Running
  aligned : cpu.spAligned = true
  memory : EntryMemory base cpu
  code : EntryCode base cpu
  canonical : BlsG1Neg.Valid (readPoint cpu.mem (cpu.readReg64 .x0))
  curve : BlsG1Double.onCurve (inputPoint cpu)

def AmbientCall.Environment {base : Word} (c : AmbientCall base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure AmbientResult {base : Word} (c : AmbientCall base) (out : State) : Prop where
  value : pointValue out.mem (c.cpu.readReg64 .x2) =
    coordinates (Crypto.BlsG1Mul.reference (scalarValue c.cpu) (inputPoint c.cpu))
  projective : G1.projectiveEq (decode (readPoint out.mem (c.cpu.readReg64 .x2)))
    (G1.mulNat (inputPoint c.cpu) (scalarValue c.cpu)) = true
  status : out.readReg64 .x0 = 0#64
  caller : BlsG1Double.ARM64.ReturnFacts c.cpu out
  platform : Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister c.cpu out
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem ambient_pair {base : Word} (a b : AmbientCall base)
    (envA : a.Environment) (envB : b.Environment) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length = stepsBound ∧
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) envA 0 a.cpu events outA ∧
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) envB 0 b.cpu events outB ∧
      AmbientResult a outA ∧ AmbientResult b outB ∧
      (∀ e ∈ events, CallAccess (scopeAt base a.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (scopeAt base b.cpu) (observedAccessEvent e)) := by
  let va := view (scopeAt base a.cpu) a.cpu
  let vb := view (scopeAt base b.cpu) b.cpu
  have ca : BlsG1Neg.Valid (readPoint va.mem (va.readReg64 .x0)) := by
    simpa only [va,view_reg,view_point] using a.canonical
  have cb : BlsG1Neg.Valid (readPoint vb.mem (vb.readReg64 .x0)) := by
    simpa only [vb,view_reg,view_point] using b.canonical
  have curveA : BlsG1Double.onCurve (inputPoint va) := by simpa only [va,view_inputPoint] using a.curve
  have curveB : BlsG1Double.onCurve (inputPoint vb) := by simpa only [vb,view_inputPoint] using b.curve
  have loadedA : (program base).CodeLoaded va.mem := view_code_loaded (image := .wrapper) a.loaded
  have loadedB : (program base).CodeLoaded vb.mem := view_code_loaded (image := .wrapper) b.loaded
  obtain ⟨sa,sb,events,pathA,pathB,count,valueA,valueB,projA,projB,retA,retB,statusA,statusB,frameA,frameB⟩ :=
    functional_trace_ethlib (view_same (scopeAt base a.cpu) (scopeAt base b.cpu) same)
      a.pc b.pc loadedA loadedB a.live b.live a.aligned b.aligned
      (view_memory a.memory) (view_memory b.memory) (view_code a.code) (view_code b.code)
      ca cb curveA curveB
  have ownedA := (generic_path pathA).borrowed_accesses (view_scoped (scopeAt base a.cpu) a.cpu.mem)
  have ownedB := (generic_path pathB).borrowed_accesses (view_scoped (scopeAt base b.cpu) b.cpu.mem)
  obtain ⟨fullA,fullPathA,sameA,outsideA⟩ := restore_path pathA a.cpu rfl
  obtain ⟨fullB,fullPathB,sameB,outsideB⟩ := restore_path pathB b.cpu rfl
  obtain ⟨outA,runA,cpuA,cellsA⟩ := scheduled_owned (generic_path fullPathA) ownedA envA 0 a.cpu rfl (fun _ _ => rfl)
  obtain ⟨outB,runB,cpuB,cellsB⟩ := scheduled_owned (generic_path fullPathB) ownedB envB 0 b.cpu rfl (fun _ _ => rfl)
  have fullValA : pointValue fullA.mem (a.cpu.readReg64 .x2) =
      coordinates (Crypto.BlsG1Mul.reference (scalarValue a.cpu) (inputPoint a.cpu)) := by
    rw [sameA] at valueA
    simpa only [va,view_reg,view_inputPoint,view_scalar,view_mem,
      BlsG1Double.pointValue, BlsFp2Mul.fieldValue, readWords_view] using valueA
  have fullValB : pointValue fullB.mem (b.cpu.readReg64 .x2) =
      coordinates (Crypto.BlsG1Mul.reference (scalarValue b.cpu) (inputPoint b.cpu)) := by
    rw [sameB] at valueB
    simpa only [vb,view_reg,view_inputPoint,view_scalar,view_mem,
      BlsG1Double.pointValue, BlsFp2Mul.fieldValue, readWords_view] using valueB
  have agreeA := BlsG1Add.Standard.ARM64.point_agrees fullA.mem outA.mem (a.cpu.readReg64 .x2) a.memory.outputValid
    (fun p hit => cellsA p (output_protected a.cpu p hit))
  have agreeB := BlsG1Add.Standard.ARM64.point_agrees fullB.mem outB.mem (b.cpu.readReg64 .x2) b.memory.outputValid
    (fun p hit => cellsB p (output_protected b.cpu p hit))
  have actualValueA := agreeA.symm.trans fullValA
  have actualValueB := agreeB.symm.trans fullValB
  have decodedA := (Crypto.BlsG1Mul.decoded_point actualValueA).2
  have decodedB := (Crypto.BlsG1Mul.decoded_point actualValueB).2
  have boundA : scalarValue a.cpu < 2^256 := (Crypto.P256.ModAdd.ARM64.readLimbs a.cpu.mem (a.cpu.readReg64 .x1)).value_lt
  have boundB : scalarValue b.cpu < 2^256 := (Crypto.P256.ModAdd.ARM64.readLimbs b.cpu.mem (b.cpu.readReg64 .x1)).value_lt
  have actualProjA := Crypto.BlsG1Mul.reference_projective_all (scalarValue a.cpu) (inputPoint a.cpu) boundA a.curve
  have actualProjB := Crypto.BlsG1Mul.reference_projective_all (scalarValue b.cpu) (inputPoint b.cpu) boundB b.curve
  have readA (reg : Arm64.Reg) : outA.readReg64 reg = fullA.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 reg) cpuA).symm
  have readB (reg : Arm64.Reg) : outB.readReg64 reg = fullB.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 reg) cpuB).symm
  rw [sameA] at retA statusA
  rw [sameB] at retB statusB
  have fullRetA : BlsG1Double.ARM64.ReturnFacts a.cpu fullA := by exact ⟨retA.returns,retA.stack,retA.live,retA.saved⟩
  have fullRetB : BlsG1Double.ARM64.ReturnFacts b.cpu fullB := by exact ⟨retB.returns,retB.stack,retB.live,retB.saved⟩
  have actualRetA : BlsG1Double.ARM64.ReturnFacts a.cpu outA := ⟨
    (congrArg State.pc cpuA).symm.trans fullRetA.returns, (congrArg State.sp cpuA).symm.trans fullRetA.stack,
    (congrArg State.status cpuA).symm.trans fullRetA.live, fun i => (readA _).trans (fullRetA.saved i)⟩
  have actualRetB : BlsG1Double.ARM64.ReturnFacts b.cpu outB := ⟨
    (congrArg State.pc cpuB).symm.trans fullRetB.returns, (congrArg State.sp cpuB).symm.trans fullRetB.stack,
    (congrArg State.status cpuB).symm.trans fullRetB.live, fun i => (readB _).trans (fullRetB.saved i)⟩
  have platA := family_platform fullPathA
  have platB := family_platform fullPathB
  have actualPlatA : Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister a.cpu outA := ⟨
    fun r held => (readA _).trans (platA.regs r held),
    (congrArg State.vregs cpuA).symm.trans platA.vectors,
    (congrArg State.fpsr cpuA).symm.trans platA.fpsr,
    (congrArg State.tpidrEl0 cpuA).symm.trans platA.threadPointer⟩
  have actualPlatB : Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister b.cpu outB := ⟨
    fun r held => (readB _).trans (platB.regs r held),
    (congrArg State.vregs cpuB).symm.trans platB.vectors,
    (congrArg State.fpsr cpuB).symm.trans platB.fpsr,
    (congrArg State.tpidrEl0 cpuB).symm.trans platB.threadPointer⟩
  refine ⟨outA,outB,events,count,runA,runB,?_,?_,ownedA,ownedB⟩
  · refine ⟨actualValueA,?_,?_,actualRetA,actualPlatA,?_⟩
    · rw [decodedA]; exact actualProjA
    · exact (readA .x0).trans statusA
    · intro p held away; exact (cellsA p held).symm.trans (outsideA p away)
  · refine ⟨actualValueB,?_,?_,actualRetB,actualPlatB,?_⟩
    · rw [decodedB]; exact actualProjB
    · exact (readB .x0).trans statusB
    · intro p held away; exact (cellsB p held).symm.trans (outsideB p away)

def ambientSpecification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := AmbientCall
  Environment := AmbientCall.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := AmbientResult
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out =>
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
      cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace ambient
def requirements : Stateless.Requirements := ambientSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine ambientSpecification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out,_,events,count,run,_,result,_,access,_⟩ := ambient_pair c c env env (same_self c.cpu)
    exact ⟨out,events,run,count.le,result,fun e he x hx => (List.mem_singleton.mp hx).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA,outB,events,_,runA,runB,_,_,_,_⟩ := ambient_pair a b envA envB same
    exact ⟨outA,outB,events,events.length,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal
end ambient
end Crypto.BlsG1Mul.ARM64.Standard
