import Proofs.BlsPsi2.ARMFinish
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgFrPow.ARMFPCR

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view
  code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

private theorem scope_view (base : Address) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, pointArea, frame, view_reg, view_sp]

private theorem point_view (sc : BorrowScope) (s : State) :
    originalPoint (view sc s) = originalPoint s := by
  unfold originalPoint Crypto.BlsPsi2.readPoint Crypto.BlsFp6Neg.readFp6 Crypto.BlsFp6Neg.readFp2
  simp only [pointArea, view_reg, view_mem, readWords, restricted_read64]

private theorem coordinate_view (sc : BorrowScope) (s : State) (p : Address) :
    readCoordinate (view sc s).mem p = readCoordinate s.mem p := by
  simp only [readCoordinate, Crypto.BlsFp6Neg.readFp2, view_mem, readWords, restricted_read64]

open Crypto.BlsG2Affine.ARM64 (inverseBase squareBase)
private abbrev AffineInverseImage := Crypto.BlsFp2Inverse.ARM64.Image

private theorem inverse_extent (base : Address) (i : AffineInverseImage) :
    (Crypto.BlsFp2Inverse.ARM64.imageAt base i).base =
      (Crypto.BlsFp2Inverse.ARM64.codeArea base i).base ∧
    (Crypto.BlsFp2Inverse.ARM64.imageAt base i).code.length =
      (Crypto.BlsFp2Inverse.ARM64.codeArea base i).bytes := by
  cases i
  · exact ⟨rfl, rfl⟩
  · exact ⟨(Crypto.BlsFp2Inverse.ARM64.nested_product_address base).symm, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem multiply_extent (base : Address) :
    (Crypto.BlsFp2MulStandard.ARM64.image base).code.length = 4720 := by
  change (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code.length = 4720
  decide +kernel

private theorem wrapper_extent (base : Address) : (Crypto.BlsG2Affine.ARM64.imageAt base .wrapper).code.length = 260 := by
  change (Crypto.BlsG2Affine.ARM64.imageAt 0#64 .wrapper).code.length = 260
  decide +kernel

private theorem affine_size (base : Address) (i : Crypto.BlsG2Affine.ARM64.Image) :
    (Crypto.BlsG2Affine.ARM64.imageAt base i).base = (Crypto.BlsG2Affine.ARM64.codeArea base i).base ∧
      (Crypto.BlsG2Affine.ARM64.imageAt base i).code.length ≤ (Crypto.BlsG2Affine.ARM64.codeArea base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl, Nat.le_of_eq (wrapper_extent base)⟩
  | multiply => exact ⟨rfl, Nat.le_of_eq (multiply_extent _)⟩
  | square i =>
    have extent := Crypto.BlsFp2SquareStandard.ARM64.program_extent (squareBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩
  | inverse i =>
    have extent := inverse_extent (inverseBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩

private theorem code_extent (base : Address) (i : Image) :
    (imageAt base i).base = (codeArea base i).base ∧
      (imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i with
  | wrapper =>
    exact ⟨rfl, by change (imageAt 0#64 .wrapper).code.length ≤ 388; decide +kernel⟩
  | affine i => exact affine_size (affineAt base) i
  | multiply i =>
    cases i with
    | wrapper =>
      constructor
      · rfl
      · simp only [imageAt, codeArea, BlsFp2MulFpStandard.ARM64.program,
          BlsFp2MulFpStandard.ARM64.wrapper, BlsFp2MulFpStandard.ARM64.wrapperRegion,
          Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, List.length_map]
        decide +kernel
    | scalar =>
      constructor
      · rfl
      · simp only [imageAt, codeArea, BlsFp2MulFpStandard.ARM64.program,
          BlsFp2MulFpStandard.ARM64.scalar, BlsFp2MulFpStandard.ARM64.scalarRegion,
          BlsFpMul.ARM64.StandardPublic.program, BlsFpMul.ARM64.StandardCall.imageRegion,
          Crypto.Poly1305.ARM64.routineImage,
          Crypto.HMACSHA256.ARM64.programAt, List.length_map]
        decide +kernel
  | negate =>
    constructor
    · rfl
    · simp only [imageAt, codeArea, BlsFp2NegStandard.ARM64.program, BlsFp2NegStandard.ARM64.imageRegion,
        Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, List.length_map]
      decide +kernel

private noncomputable def clip {base : Address} (c : Invocation base) : ClosedInvocation base := by
  let sc := scope base c.cpu
  refine {
    c with
    cpu := view sc c.cpu
    noCodeWrite := fun p h => c.noCodeWrite p (scope_view base sc c.cpu ▸ h)
    noConstantWrite := fun p h => c.noConstantWrite p (scope_view base sc c.cpu ▸ h)
    loaded := ?_
    readPoint := fun p h => restrict_byte_read (.inr (.inl h)) (c.readPoint p h)
    writePoint := fun p h => restrict_byte_write (.inl h) (c.writePoint p h)
    readStack := fun p h => restrict_byte_read (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => restrict_byte_write (.inr h) (c.writeStack p h)
    readConstants := fun p h => restrict_byte_read (.inl (.inr h)) (c.readConstants p h)
    canonical := by
      change BlsG2Neg.Valid (originalPoint (view sc c.cpu))
      rw [point_view sc c.cpu]
      exact c.canonical
    scalarValue := by simpa only [view_mem, readWords, restricted_read64] using c.scalarValue
    oneValue := by simpa only [view_mem, readWords, restricted_read64] using c.oneValue
    mulModulus := by simpa only [view_mem, readWords, restricted_read64] using c.mulModulus
    mulInverse := by simpa only [view_mem, restricted_read64] using c.mulInverse
    negPool := by simpa only [view_mem, readWords, restricted_read64] using c.negPool
    affineExponent := by simpa only [view_mem, readWords, restricted_read64] using c.affineExponent
    affineOne := by simpa only [view_mem, readWords, restricted_read64] using c.affineOne
    affineModulus := by simpa only [view_mem, readWords, restricted_read64] using c.affineModulus
    affineInverse := by simpa only [view_mem, restricted_read64] using c.affineInverse
    affineSquare := by simpa only [view_mem, readWords_view] using c.affineSquare
    affineMulPoolValue := by simpa only [view_mem, readWords, restricted_read64] using c.affineMulPoolValue
    affineMulPoolInverse := by simpa only [view_mem, restricted_read64] using c.affineMulPoolInverse
    affineInverseAddValue := by simpa only [view_mem, readWords, restricted_read64] using c.affineInverseAddValue
    affineInverseNegateValue := by simpa only [view_mem, readWords, restricted_read64] using c.affineInverseNegateValue
    affineSquarePoolValue := fun op => by simpa only [view_mem, readWords, restricted_read64] using c.affineSquarePoolValue op
    permissions := ?_ }
  · intro i
    apply code_view (c.loaded i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    rw [(code_extent base i).1]
    exact caller_region_contains_offset _ (c.validCode i) j (lt_of_lt_of_le hj (code_extent base i).2)
  · rw [scope_view]
    exact view_scoped sc c.cpu.mem

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Invocation base) (out : State) : Prop where
  value : readState out.mem (pointAddr c.cpu) = reference (originalPoint c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(pointArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem projected_point {base : Address} (c : Invocation base) {s t : State}
    (agrees : SameCellsOn (scope base c.cpu).protected s.mem t.mem) :
    readState s.mem (pointAddr c.cpu) = readState t.mem (pointAddr c.cpu) := by
  have part (i : Fin 3) :
      readCoordinate s.mem (coordinateArea (pointAddr c.cpu) i).base =
        readCoordinate t.mem (coordinateArea (pointAddr c.cpu) i).base := by
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (coordinate_valid c.pointValid i)
    exact fun p h => agrees p (.inr (.inl (coordinate_inside c.pointValid i p h)))
  exact congrArg₂ Prod.mk (part 0) (congrArg₂ Prod.mk (part 1) (part 2))

def Scheduled {base : Address} (c : Invocation base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
  (∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
  ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
    readState serial.mem (c.cpu.readReg64 .x0) = reference (originalPoint c.cpu) ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

theorem scheduled_fpcr {base : Address} (c : Invocation base) (env : c.Environment)
    {events : List InstructionObservation} {out : State}
    (path : LinkedSchedule (imageAt base) env 0 c.cpu events out) (fpcr : BitVec 32) :
    FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule path fpcr

theorem realize {base : Address} (c : Invocation base) (env : c.Environment)
    {s : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) (clip c).cpu events s)
    (result : Finished (clip c).toInvocation s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  let small := clip c
  have start : small.cpu = view (scope base c.cpu) c.cpu := rfl
  have owned : ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa only [show (clip c).cpu = small.cpu from rfl, start, scope_view] using
      walk.borrowed_accesses small.permissions
  obtain ⟨serial, native, endpoint, frame⟩ := restore_linked_path walk c.cpu start
  obtain ⟨out,scheduled,cpu,memory⟩ := native.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have nativeValue : readState serial.mem (pointAddr c.cpu) = reference (originalPoint c.cpu) := by
    have value := result.point
    rw [endpoint] at value
    simpa only [show (clip c).cpu = small.cpu from rfl, start, point_view _ _,
      readState, pointAddr, view_reg, coordinate_view] using value
  have value := (projected_point c memory).symm.trans nativeValue
  have initial : CPUProjection small.cpu = CPUProjection c.cpu := rfl
  have final : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu small.cpu s out initial final result.abi
  refine ⟨out,⟨scheduled,scheduled_fpcr c env scheduled,serial,native,nativeValue,frame⟩,
    ⟨value,?_,?_,abi,?_,?_⟩,owned⟩
  · have same : s.readReg64 .x0 = out.readReg64 .x0 := by
      simpa only [projection_read64] using congrArg (fun (q : State) => q.readReg64 .x0) final
    exact same.symm.trans result.status
  · exact (congrArg State.pc final).symm.trans result.pc
  · exact (congrArg State.status final).symm.trans result.live
  · intro p borrowed awayStack awayPoint
    exact (memory p borrowed).symm.trans (frame p (fun h => h.elim awayPoint awayStack))

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun {base} c env profile events out cost =>
    Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_psi2

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨_,_,events,limit,walk,outcome,_,_⟩ :=
      complete_paired (clip c).toInvocation (clip c).toInvocation ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨out,history,result,touches⟩ := realize c env walk outcome
    exact ⟨out,events,history,limit,result,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ touches event seen⟩
  · intro base c d envC envD same profile
    have publicEq : SamePublic c.cpu d.cpu := same
    have viewPublic : SamePublic (clip c).cpu (clip d).cpu :=
      ⟨publicEq.pc, publicEq.sp, publicEq.point, publicEq.continuation⟩
    obtain ⟨_,_,events,_,left,resultC,right,resultD⟩ := complete_paired (clip c).toInvocation (clip d).toInvocation viewPublic
    obtain ⟨outC,historyC,_,_⟩ := realize c envC left resultC
    obtain ⟨outD,historyD,_,_⟩ := realize d envD right resultD
    exact ⟨outC,outD,events,(events.map profile).sum,⟨historyC,rfl⟩,⟨historyD,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal
#print axioms scheduled_fpcr

end bls_psi2
end Crypto.BlsPsi2.ARM64
