import Proofs.BlsG1AddAffine.RISCVEqual
import Proofs.BlsG1Mul.RISCVStandardDoubleView

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.RISCV64.Ambient

open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (read_field_agree)


open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register)
open Crypto.BlsG1Mul.Standard.RISCV64 (point_view point_value_view)
open Crypto.BlsFp6Mul.RISCV64 (restore_replay restricted_read8 restricted_exec restricted_scope restricted_read restricted_write restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def firstPoint (s : CPU) := BlsG1Double.readPoint s.mem (layout s).first
def secondPoint (s : CPU) := readAffine s.mem (layout s).second

/-- Native caller state with the required buffers, linked code and ABI resources. -/
structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  sourceValid : ∀ second, (inputRegion (layout cpu) second).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : ∀ op, (poolRegion cpu op).Valid
  oneValid : (oneRegion cpu).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  stackSource : ∀ second, (stackRegion cpu).Disjoint (inputRegion (layout cpu) second)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion cpu op)
  stackOne : (stackRegion cpu).Disjoint (oneRegion cpu)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion cpu)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r)
  disjoint : ∀ second,
    (pointRegion (layout cpu).destination).Disjoint (inputRegion (layout cpu) second)
  readSource : ∀ second, ReadWindow (inputRegion (layout cpu) second) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ∀ op, ReadWindow (poolRegion cpu op) cpu.mem
  readOne : ReadWindow (oneRegion cpu) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : ∀ second, (source (layout cpu) second).toNat % 8 = 0
  outputAligned : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ side i, inputValue (layout cpu) cpu.mem side i < modulus
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords cpu.mem (poolRegion cpu op).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  curveFirst : onCurve (decode (firstPoint cpu))
  curveSecond : onCurve (decodeAffine (secondPoint cpu))

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scopeAt c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt c.cpu)

def SailExecution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (firstPoint c.cpu) (secondPoint c.cpu)
  caller : ReturnFacts c.cpu out
  status : out.reg 10#5 = 0
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Addr} (c : Call base) {s t : CPU}
    (holds : BorrowAgreement (scopeAt c.cpu).protected s t) :
    pointValue t.mem (layout c.cpu).destination = pointValue s.mem (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      Crypto.BlsFp2Mul.fieldValue t.mem (p+BitVec.ofNat 64 (48 * (Fin.val i))) =
        Crypto.BlsFp2Mul.fieldValue s.mem (p+BitVec.ofNat 64 (48 * (Fin.val i))) := by
    let region := slice (pointRegion p) (48 * (Fin.val i)) 48
    have fit : 48 * (Fin.val i) + 48 ≤ (pointRegion p).bytes := by change _ ≤ 144; have := i.isLt; omega
    have word := slice_valid _ _ _ c.outputValid fit (by decide : 0 < 48)
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ word
    intro addr hit
    exact (holds.memory addr (.inr (.inl (slice_inside _ _ _ c.outputValid fit (by decide) _ hit)))).symm
  have zero := read 0
  change Crypto.BlsFp2Mul.fieldValue t.mem (p+0#64) = Crypto.BlsFp2Mul.fieldValue s.mem (p+0#64) at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

private theorem add_scope_view (sc : BorrowScope) (s : CPU) :
    scopeAt (view sc s) = scopeAt s := by
  rfl

private theorem add_placed_view (s : CPU) (placed : Placed s s)
    (valid : ∀ r, (extent s r).Valid) :
    Placed (view (scopeAt s) s) (view (scopeAt s) s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r i hi
    change UInt8.ofBitVec ((Crypto.BlsFp6Mul.RISCV64.restrictMem (scopeAt s) s.mem).read8
      (r.addr s + BitVec.ofNat 64 i)) = _
    rw [restricted_read8]
    exact placed.image r i hi
  · intro r
    have held : ∀ i < Crypto.Keccak256.byteLength r.bytes + 2,
        (scopeAt s).protected (r.addr s + BitVec.ofNat 64 i) := by
      intro i hi
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (valid r) i hi⟩)
    change (Crypto.BlsFp6Mul.RISCV64.restrictMem (scopeAt s) s.mem).canExec
      (r.addr s) (Crypto.Keccak256.byteLength r.bytes + 2) = true
    rw [restricted_exec held]
    exact placed.exec r
  · intro r
    change (r.addr s).toNat % 2 = 0
    exact placed.even r

private theorem add_view_permissions (s : CPU) :
    Crypto.HMACSHA256.RISCV64.ScopedPermissions
      (scopeAt (view (scopeAt s) s))
      (view (scopeAt s) s).mem := by
  rw [add_scope_view, view_mem]
  exact restricted_scope _ _

private theorem restore_add_path {scope : BorrowScope} {start small output : CPU}
    {events : List (List Crypto.RISCV64.Access)}
    (path : Path start small events output)
    (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Path start actual events out ∧
      output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | segment image lead _ ih =>
    obtain ⟨mid, head, eq, changes⟩ := restore_replay lead actual seen
    obtain ⟨out, tail, final, remaining⟩ := ih mid eq
    exact ⟨out, .segment image head tail, final, fun p away => (remaining p away).trans (changes p away)⟩

private theorem add_value_restored {base : BitVec 64} (actual out small : CPU)
    (c : Invocation base)
    (sc : BorrowScope) (seen : c.cpu = view sc actual)
    (same : small = view sc out)
    (result : SerialResult c small) :
    pointValue out.mem (layout actual).destination =
      reference (firstPoint actual)
        (secondPoint actual) := by
  have value := result.value
  rw [seen, same] at value
  simpa only [layout, firstPoint,
    secondPoint, view_register, view_mem,
    point_view, point_value_view, readAffine, readWords, restricted_read64] using value

private theorem window_read {s : CPU} (r : Region) (valid : r.Valid)
    (grant : ReadWindow r s.mem)
    (held : ∀ p, r.Contains p → (scopeAt s).protected p) :
    ReadWindow r (view (scopeAt s) s).mem := by
  intro i aligned fits
  have h : ∀ j < 8, (scopeAt s).protected (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset r valid _ (by omega))
  have same := restricted_read (scope := scopeAt s) (m := s.mem) h
  have prior := grant i aligned fits
  simpa only [view_mem, Access.permitted, Crypto.RISCV64.Width.bytes, same] using prior

private theorem window_write {s : CPU} (r : Region) (valid : r.Valid)
    (grant : WriteWindow r s.mem)
    (held : ∀ p, r.Contains p → (scopeAt s).exclusive p) :
    WriteWindow r (view (scopeAt s) s).mem := by
  intro i aligned fits
  have h : ∀ j < 8, (scopeAt s).exclusive (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset r valid _ (by omega))
  have same := restricted_write (scope := scopeAt s) (m := s.mem) h
  have prior := grant i aligned fits
  simpa only [view_mem, Access.permitted, Crypto.RISCV64.Width.bytes, same] using prior


private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := scopeAt c.cpu
  let small := view sc c.cpu
  refine { cpu := small
           pc := c.pc
           placed := add_placed_view c.cpu c.placed c.codeValid
           permissions := add_view_permissions c.cpu
           sourceValid := c.sourceValid
           outputValid := c.outputValid
           stackValid := c.stackValid
           poolValid := c.poolValid
           oneValid := c.oneValid
           codeValid := c.codeValid
           stackSource := c.stackSource
           stackOutput := c.stackOutput
           stackPool := c.stackPool
           stackOne := c.stackOne
           stackCode := c.stackCode
           outPool := c.outPool
           outOne := c.outOne
           outCode := c.outCode
           aliases := .inr (c.disjoint false)
           outputAffine := c.disjoint true
           readSource := ?_
           readStack := ?_
           readPool := ?_
           readOne := ?_
           writeStack := ?_
           writeOutput := ?_
           stackAligned := c.stackAligned
           returnAligned := c.returnAligned
           sourceAligned := c.sourceAligned
           outputAligned := c.outputAligned
           canonical := ?_
           oneMatches := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · intro side
    apply window_read _ (c.sourceValid side) (c.readSource side)
    intro p inside
    by_cases output : (pointRegion (layout c.cpu).destination).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr ⟨⟨side,inside⟩, output⟩))
  · exact window_read _ c.stackValid c.readStack (fun _ h => .inr (.inr h))
  · intro op
    exact window_read _ (c.poolValid op) (c.readPool op) (fun _ h => .inl (.inr (.inl (.inl ⟨op,h⟩))))
  · exact window_read _ c.oneValid c.readOne (fun _ h => .inl (.inr (.inl (.inr h))))
  · exact window_write _ c.stackValid c.writeStack (fun _ h => .inr h)
  · exact window_write _ c.outputValid c.writeOutput (fun _ h => .inl h)
  · intro side i
    simpa [inputValue, Crypto.BlsFp2Mul.fieldValue, readWords, restricted_read64, small, sc] using c.canonical side i
  · simpa [readWords, restricted_read64, small, sc] using c.oneMatches
  · intro op
    simpa [readWords, restricted_read64, small, sc] using c.modulusMatches op
  · simpa [small, sc, restricted_read64] using c.inverseMatches

private theorem path_at {s t first last : CPU} {events : List (List Access)}
    (same : s.pc = t.pc) (path : Path s first events last) : Path t first events last := by
  induction path with
  | nil curr => exact .nil curr
  | segment image front _ ih =>
    have address : image.addr s = image.addr t := by cases image <;> simp [Image.addr,same]
    rw [address] at front
    exact .segment image front ih

/-- Interleaved native execution and its serial witness on the same complete caller state. -/
def Scheduled {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution c env events out ∧
    ∃ serialOut, Path c.cpu c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

private theorem checked {base : Addr} (c : Call base) (env : c.Environment) :
    ∃ out events, Transcript (clipped c) events ∧
      Scheduled c env events out ∧ Result c out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  let small := clipped c
  have clippedState : small.cpu = view (scopeAt c.cpu) c.cpu := rfl
  obtain ⟨smallOut,events,path,trace,result⟩ := serial small
  have rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
    simpa only [clippedState, add_scope_view] using path.borrowed_accesses small.permissions
  obtain ⟨serialOut,restored,endpoint,frame⟩ := restore_add_path path c.cpu clippedState
  have serialPath : Path c.cpu c.cpu events serialOut := path_at (s := small.cpu) (t := c.cpu) rfl restored
  obtain ⟨out,walk,agreement⟩ := serialPath.scheduled env.schedule 0 c.placed env.placement.held
    (BorrowAgreement.refl _ _) rights
  obtain ⟨machine,sail,viewState,system⟩ := walk.to_sail env.placement rights env.board env.initial
  have value := add_value_restored c.cpu serialOut smallOut small (scopeAt c.cpu) clippedState endpoint result
  have reg (r : Reg) : out.reg r = serialOut.reg r := by simp only [CPU.reg,agreement.registers]
  have caller := result.caller
  rw [clippedState,endpoint] at caller
  have status := result.status
  rw [endpoint] at status
  refine ⟨out,events,trace,⟨⟨machine,sail,viewState,system⟩,serialOut,serialPath,frame⟩,
    ⟨(output_agrees c agreement).trans value,⟨?_,?_,?_⟩,?_,⟨?_,?_⟩,?_⟩,rights⟩
  · exact agreement.pc.symm.trans caller.pc
  · exact (reg _).trans caller.sp
  · exact fun i => (reg _).trans (caller.saved i)
  · exact (reg _).trans status
  · exact (reg _).trans (serialPath.platform c.placed _ (.inl rfl))
  · exact (reg _).trans (serialPath.platform c.placed _ (.inr rfl))
  · exact fun p grant away => (agreement.memory p grant).symm.trans (frame p away)

/-- The serial path of the checked ambient call, including the full frame
    needed to compose it with a caller that keeps data in its own stack. -/
structure NativeRun {base : Addr} (c : Call base) (events : List (List Access)) (out : CPU) : Prop where
  path : Path c.cpu c.cpu events out
  result : Result c out
  frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem native_run {base : Addr} (c : Call base) :
    ∃ out events, Transcript (clipped c) events ∧ NativeRun c events out := by
  let small := clipped c
  have clippedState : small.cpu = view (scopeAt c.cpu) c.cpu := rfl
  obtain ⟨smallOut,events,path,trace,result⟩ := serial small
  obtain ⟨serialOut,restored,endpoint,frame⟩ := restore_add_path path c.cpu clippedState
  have serialPath : Path c.cpu c.cpu events serialOut := path_at (s := small.cpu) (t := c.cpu) rfl restored
  have value := add_value_restored c.cpu serialOut smallOut small (scopeAt c.cpu) clippedState endpoint result
  have caller := result.caller
  rw [clippedState,endpoint] at caller
  have status := result.status
  rw [endpoint] at status
  exact ⟨serialOut,events,trace,serialPath,⟨value,⟨caller.pc,caller.sp,fun i => caller.saved i⟩,status,
    ⟨serialPath.platform c.placed _ (.inl rfl),serialPath.platform c.placed _ (.inr rfl)⟩,
    fun p _ h => frame p h⟩,frame⟩

theorem paired_native {base : Addr} (a b : Call base) (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, NativeRun a events u ∧ NativeRun b events v ∧
      events.length ≤ traceBound := by
  obtain ⟨u,e,traceA,runA⟩ := native_run a
  obtain ⟨v,f,traceB,runB⟩ := native_run b
  have sameInputs : SamePublic (clipped a).cpu (clipped b).cpu :=
    by
      refine ⟨same.pc, same.sp, same.first, ?_, ?_, same.second, same.result, same.link⟩
      · simpa only [clipped, layout, view_mem, view_register, point_view] using same.firstValue
      · simpa only [clipped, layout, view_mem, view_register, readAffine, readWords, restricted_read64] using same.secondValue
  rw [← transcript_public (clipped a) (clipped b) sameInputs traceA traceB] at runB
  exact ⟨u,v,e,runA,runB,transcript_count traceA⟩

/-- Composition at a call site needs the scheduled executions and the
    corresponding return facts for that same pair of executions. -/
theorem paired_scheduled {left right : Addr} (a : Call left) (b : Call right)
    (envA : a.Environment) (envB : b.Environment) (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, SailExecution a envA events u ∧ SailExecution b envB events v ∧
      Result a u ∧ Result b v ∧ events.length ≤ traceBound ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scopeAt a.cpu) (memoryEvent x)) ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scopeAt b.cpu) (memoryEvent x)) := by
  have addr := a.pc.symm.trans (same.pc.trans b.pc)
  subst right
  obtain ⟨u,e,traceA,runA,ra,ownA⟩ := checked a envA
  obtain ⟨v,f,traceB,runB,rb,ownB⟩ := checked b envB
  have sameInputs : SamePublic (clipped a).cpu (clipped b).cpu :=
    by
      refine ⟨same.pc, same.sp, same.first, ?_, ?_, same.second, same.result, same.link⟩
      · simpa only [clipped, layout, view_mem, view_register, point_view] using same.firstValue
      · simpa only [clipped, layout, view_mem, view_register, readAffine, readWords, restricted_read64] using same.secondValue
  rw [← transcript_public (clipped a) (clipped b) sameInputs traceA traceB] at runB ownB
  exact ⟨u,v,e,runA.1,runB.1,ra,rb,transcript_count traceA,ownA,ownB⟩

#print axioms paired_scheduled

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => traceBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_add_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out,events,trace,run,result,rights⟩ := checked c env
    refine ⟨out,events,run,(transcript_count trace),result,?_⟩
    intro e place a seen
    obtain ⟨access,mem,rfl⟩ := List.mem_map.mp seen
    exact rights e place access mem
  · intro base a b envA envB same _
    obtain ⟨outA,e,traceA,runA,_,_⟩ := checked a envA
    obtain ⟨outB,f,traceB,runB,_,_⟩ := checked b envB
    change SamePublic a.cpu b.cpu at same
    have sameInputs : SamePublic (clipped a).cpu (clipped b).cpu :=
      by
        refine ⟨same.pc, same.sp, same.first, ?_, ?_, same.second, same.result, same.link⟩
        · simpa only [clipped, layout, view_mem, view_register, point_view] using same.firstValue
        · simpa only [clipped, layout, view_mem, view_register, readAffine, readWords, restricted_read64] using same.secondValue
    rw [← transcript_public (clipped a) (clipped b) sameInputs traceA traceB] at runB
    exact ⟨outA,outB,e,_,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g1_add_affine
end Crypto.BlsG1AddAffine.RISCV64.Ambient
