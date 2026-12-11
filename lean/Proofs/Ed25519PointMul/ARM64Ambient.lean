import Proofs.Ed25519PointMul.ARM64ABI

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp12Mul.ARM64
  (view view_scoped view_mem view_sp view_reg code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def wrapperRegion (base : Word) : Region := ⟨base, 444⟩

def shared (base : Word) (s : State) (p : Word) : Prop :=
  (wrapperRegion base).Contains p ∨ doubleCode base p ∨ addCode base p ∨
    (PointAdd.ARM64.coefficientRegion (addBase base)).Contains p ∨
    (inputScalar s).Contains p ∨ (inputPoint s).Contains p

def borrow (base : Word) (s : State) : BorrowScope where
  shared := shared base s
  exclusive p := (stackRegion s).Contains p ∨ (outputPoint s).Contains p

set_option maxRecDepth 16000 in
theorem wrapperCode (base : Word) :
    (pointMulProgram base).base = base ∧ (pointMulProgram base).code.length = (wrapperRegion base).bytes := by
  exact ⟨rfl, by change (instructions.foldl (· ++ ·) #[]).size = 444; decide +kernel⟩

private theorem programHeld {sc : BorrowScope} {prog : Program} {region : Region}
    (binding : prog.base = region.base ∧ prog.code.length = region.bytes) (valid : region.Valid)
    (held : ∀ p, region.Contains p → sc.protected p) :
    ∀ i < prog.code.length, sc.protected (prog.base + BitVec.ofNat 64 i) := by
  intro i hi
  rw [binding.1]
  exact held _ (caller_region_contains_offset region valid i (binding.2 ▸ hi))

theorem viewPoint (sc : BorrowScope) (s : State) (p : Word) :
    pointAt (view sc s) p = pointAt s p := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, Vector.getElem_ofFn, view_mem, restricted_read8]

theorem viewScalar (sc : BorrowScope) (s : State) (p : Word) :
    scalarAt (view sc s) p = scalarAt s p := by
  apply Vector.ext
  intro j hj
  simp only [scalarAt, Vector.getElem_ofFn, view_mem, restricted_read8]

private theorem wrapperFits {base : Word} (c : Invocation base) : (wrapperRegion base).Valid := by
  have h := (codeLoaded_iff.mp c.wrapper).2.1
  rw [(wrapperCode base).1, (wrapperCode base).2] at h
  exact h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
noncomputable def Invocation.clipped {base : Word} (c : Invocation base) : Invocation base := by
  let sc := borrow base c.cpu
  have sameInput : inputPoint (view sc c.cpu) = inputPoint c.cpu := by unfold inputPoint; rw [view_reg]
  have sameScalar : inputScalar (view sc c.cpu) = inputScalar c.cpu := by unfold inputScalar; rw [view_reg]
  have sameOutput : outputPoint (view sc c.cpu) = outputPoint c.cpu := by unfold outputPoint; rw [view_reg]
  have stack : stackRegion (view sc c.cpu) = stackRegion c.cpu := rfl
  have subStack (p : Word) (h : (roundStack { c.cpu with sp := c.cpu.sp - 480#64 }).Contains p) :
      (stackRegion c.cpu).Contains p := stackAtLoop c rfl p h
  refine { cpu := view sc c.cpu
           entry := c.entry
           running := c.running
           wrapper := code_view c.wrapper (programHeld (wrapperCode base) (wrapperFits c) (fun _ hp => .inl (.inl hp)))
           stackFits := c.stackFits
           stackAligned := c.stackAligned
           stackRead := fun p hp => restrict_byte_read (.inr (.inl (stack ▸ hp))) (c.stackRead p (stack ▸ hp))
           stackWrite := fun p hp => restrict_byte_write (.inl (stack ▸ hp)) (c.stackWrite p (stack ▸ hp))
           inputFits := sameInput.symm ▸ c.inputFits
           inputRead := fun p hp => restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr (sameInput ▸ hp)))))))
             (c.inputRead p (sameInput ▸ hp))
           inputSeparate := stack.symm ▸ sameInput.symm ▸ c.inputSeparate
           inputValid := ?_
           scalarFits := sameScalar.symm ▸ c.scalarFits
           scalarRead := fun p hp => restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inl (sameScalar ▸ hp)))))))
             (c.scalarRead p (sameScalar ▸ hp))
           scalarSeparate := stack.symm ▸ sameScalar.symm ▸ c.scalarSeparate
           outputFits := sameOutput.symm ▸ c.outputFits
           outputWrite := fun p hp => restrict_byte_write (.inr (sameOutput ▸ hp)) (c.outputWrite p (sameOutput ▸ hp))
           outputSeparate := stack.symm ▸ sameOutput.symm ▸ c.outputSeparate
           outputInput := sameOutput.symm ▸ sameInput.symm ▸ c.outputInput
           outputScalar := sameOutput.symm ▸ sameScalar.symm ▸ c.outputScalar
           link := ?_
           workspace := ?_
           coefficientStack := stack.symm ▸ c.coefficientStack }
  · rw [sameInput, viewPoint]
    exact c.inputValid
  · rw [view_reg]
    exact c.link
  let w := c.workspace
  refine { low := w.low
           high := w.high
           aligned := w.aligned
           baseAligned := w.baseAligned
           read := fun p hp => restrict_byte_read (.inr (.inl (subStack p hp))) (w.read p hp)
           write := fun p hp => restrict_byte_write (.inl (subStack p hp)) (w.write p hp)
           doubleDisjoint := w.doubleDisjoint
           addDisjoint := w.addDisjoint
           coefficientDisjoint := w.coefficientDisjoint
           doubleText := code_view w.doubleText (programHeld (PointDouble.ARM64.wrapperCode _) w.doubleFits
             (fun _ hp => .inl (.inr (.inl (.inl hp)))))
           doubleChild := fun op => code_view (w.doubleChild op) (programHeld (PointDouble.ARM64.childrenCode _ op)
             (w.doubleChildFits op) (fun _ hp => .inl (.inr (.inl (.inr ⟨op, hp⟩)))))
           doubleFits := w.doubleFits
           doubleChildFits := w.doubleChildFits
           addText := code_view w.addText (programHeld (PointAdd.ARM64.wrapperCode _) w.addFits
             (fun _ hp => .inl (.inr (.inr (.inl (.inl hp))))))
           addChild := fun op => code_view (w.addChild op) (programHeld (PointAdd.ARM64.childrenCode _ op)
             (w.addChildFits op) (fun _ hp => .inl (.inr (.inr (.inl (.inr ⟨op, hp⟩))))))
           addFits := w.addFits
           addChildFits := w.addChildFits
           coefficientFits := w.coefficientFits
           coefficientLoaded := ?_
           coefficientRead := fun p hp => restrict_byte_read (.inl (.inr (.inr (.inr (.inl hp))))) (w.coefficientRead p hp) }
  intro j
  change UInt8.ofBitVec ((restrictMem sc c.cpu.mem).read8 _) = _
  rw [restricted_read8]
  exact w.coefficientLoaded j

theorem viewProjection {s : State} (sc : BorrowScope) : CPUProjection (view sc s) = CPUProjection s := by
  cases s
  rfl

structure ActualResult {base : Word} (c : Invocation base) (out : State) : Prop where
  value : Result (scalarAt c.cpu (inputScalar c.cpu).base) (pointAt c.cpu (inputPoint c.cpu).base)
    (pointAt out (outputPoint c.cpu).base) c.inputValid
  returns : ReturnResult c.cpu out
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrow base c.cpu).protected p → ¬(borrow base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

set_option maxHeartbeats 2000000 in
theorem actualResult {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) :
    ∃ out events, LinkedSchedule (image base) env 0 c.cpu events out ∧ events.length ≤ 847701 ∧
      ActualResult c out ∧ ∀ ev ∈ events, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨small, events, run, count, claim, _⟩ := serialResult c.clipped
  have smallABI := modeledABI run claim.returns
  have owned := run.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  obtain ⟨serial, path, endpoint, outside⟩ := restore_linked_path run c.cpu rfl
  obtain ⟨out, scheduled, registers, cells⟩ := path.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have sameCPU : CPUProjection small = CPUProjection out := by rw [endpoint, viewProjection, registers]
  have regs (r : Reg) : out.readReg64 r = small.readReg64 r := by
    rw [← projection_read64 out, ← sameCPU, projection_read64]
  have tag : ∀ r, c.clipped.cpu.readReg64 r = c.cpu.readReg64 r := view_reg _ _
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, (congrArg State.sp sameCPU).symm.trans smallABI.stack,
      (congrArg State.vregs sameCPU).symm.trans smallABI.vectors, (congrArg State.fpsr sameCPU).symm.trans smallABI.fpsr,
      (congrArg State.tpidrEl0 sameCPU).symm.trans smallABI.threadPointer⟩
    funext i
    exact (regs _).trans ((congrFun smallABI.nonvolatile i).trans (tag _))
  have outBytes : pointAt small (outputPoint c.clipped.cpu).base = pointAt out (outputPoint c.cpu).base := by
    change pointAt small (c.clipped.cpu.readReg64 .x2) = _
    rw [tag, endpoint, viewPoint]
    apply keepPoint
    intro j
    exact cells _ (.inr (.inr (caller_region_contains_offset _ c.outputFits j.val j.isLt)))
  have inBytes : pointAt c.clipped.cpu (inputPoint c.clipped.cpu).base = pointAt c.cpu (inputPoint c.cpu).base := by
    change pointAt c.clipped.cpu (c.clipped.cpu.readReg64 .x1) = _
    rw [tag]
    exact viewPoint _ _ _
  have scalarBytes : scalarAt c.clipped.cpu (inputScalar c.clipped.cpu).base =
      scalarAt c.cpu (inputScalar c.cpu).base := by
    change scalarAt c.clipped.cpu (c.clipped.cpu.readReg64 .x0) = _
    rw [tag]
    exact viewScalar _ _ _
  refine ⟨out, events, scheduled, count, ⟨?_, ⟨?_, ?_, abi.stack, ?_, ?_⟩, abi,
    fun p held untouched => (cells p held).symm.trans (outside p untouched)⟩, owned⟩
  · have h (p q : _) (r : _) (valid : Crypto.Ed25519.PointEncode.WellFormed q) :
        Result p q r valid → ∀ newValid, Result p q r newValid := fun h _ => h
    exact h _ _ _ _ (by simpa only [scalarBytes, inBytes, outBytes] using claim.result) _
  · exact (congrArg State.pc sameCPU).symm.trans (claim.returns.pc.trans (tag _))
  · exact (congrArg State.status sameCPU).symm.trans claim.returns.live
  · exact (regs _).trans claim.returns.status
  · intro j
    exact (regs _).trans ((claim.returns.saved j).trans (tag _))

#print axioms actualResult

end Crypto.Ed25519.PointMul.ARM64
