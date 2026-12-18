import Proofs.BlsSimpleSwu.X86Path

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsG2Uncompress.X86_64 (CallArgs Preserved RootRoom native_limbs)
open Crypto.BlsFp2Sqrt.X86_64 (SqrtBuild Resources poolArea returnArea inputArea outputArea)
open Crypto.BlsFp2Sqrt.X86_64 renaming frame → rootFrame

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

theorem root_enter [build : SqrtBuild] (h : RootRoom a.rip ra a) (args : CallArgs a t)
    (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (ok : (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical) :
    ∃ c : Resources a.rip, c.authority = ra ∧ c.cpu = t := by
  have stk : rootFrame t = rootFrame a := by rw [rootFrame, rootFrame, args.sp]
  have lnk : returnArea t = returnArea a := by rw [returnArea, returnArea, args.sp]
  have inp : inputArea t = inputArea a := by rw [inputArea, inputArea, args.first]
  have out : outputArea t = outputArea a := by rw [outputArea, outputArea, args.second]
  have poolSize : (poolArea a.rip).bytes = 56 := by
    unfold poolArea BlsFpPow.X86_64.Standard.poolArea
    cases build.adx <;> rfl
  refine ⟨{
    cpu := t
    authority := ra
    pc := args.pc
    active := live
    returnPC := link
    loaded := fun i => st.code (h.codeValid i) (h.imageFixed i) (h.loaded i)
    exclusiveShared := ?_
    canonicalInput := ?_
    executeCode := h.executeCode
    codeValid := h.codeValid
    childPC := h.childPC
    stackAvailable := by simp only [args.sp]; exact h.stackAvailable
    stackAligned := by simp only [args.sp]; exact h.stackAligned
    input := by simp only [inp]; exact h.input
    returnSlot := by simp only [lnk]; exact h.returnSlot
    exponent := h.exponent
    half := h.half
    inverseLiteral := h.inverseLiteral
    one := h.one
    addLiteral := h.addLiteral
    pool := h.pool
    outputValid := by simp only [out]; exact h.outputValid
    stackRead := by simp only [stk]; exact h.stackRead
    stackWrite := by simp only [stk]; exact h.stackWrite
    outputWrite := by intro _; rw [out]; exact h.outputWrite
    outputInput := by simp only [inp, out]; exact h.outputInput
    stackInput := by simp only [stk, inp]; exact h.stackInput
    stackOutput := by simp only [stk, out]; exact h.stackOutput
    alignedInput := by simp only [inp]; exact h.alignedInput
    alignedOutput := by simp only [out]; exact h.alignedOutput
    alignedExponent := h.alignedExponent
    alignedHalf := h.alignedHalf
    alignedInverse := h.alignedInverse
    alignedAdd := h.alignedAdd
    alignedPool := h.alignedPool
    exponentValue := by rw [st.limbs _ h.exponent.extent h.exponentFixed (by exact Nat.le_refl _)]; exact h.exponentValue
    halfValue := by rw [st.limbs _ h.half.extent h.halfFixed (by exact Nat.le_refl _)]; exact h.halfValue
    inversePower := by rw [st.limbs _ h.inverseLiteral.extent h.inverseLiteralFixed (by exact Nat.le_refl _)]; exact h.inversePower
    oneValue := by rw [st.limbs _ h.one.extent h.oneFixed (by exact Nat.le_refl _)]; exact h.oneValue
    addValue := by rw [st.limbs _ h.addLiteral.extent h.addLiteralFixed (by exact Nat.le_refl _)]; exact h.addValue
    modulusValue := by rw [st.limbs _ h.pool.extent h.poolFixed (by rw [poolSize]; decide)]; exact h.modulusValue
    inverseValue := by
      rw [st.word _ h.pool.extent h.poolFixed 48 (by rw [poolSize])]
      exact h.inverseValue }, rfl, rfl⟩
  · intro p hit
    rw [lnk]
    apply h.exclusiveShared
    change (rootFrame t).Contains p ∨ (outputArea t).Contains p at hit
    rw [stk, out] at hit
    exact hit
  · simp only [inputArea, native_limbs]
    exact ok

#print axioms root_enter

end Crypto.BlsSimpleSwu.X86_64
