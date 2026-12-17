import Proofs.BlsG2Uncompress.X86RootPair

set_option maxRecDepth 25000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFp2Sqrt.X86_64
open Crypto.BlsFpMul.X86_64 (Readable)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)

variable [build : SqrtBuild]

structure RootRoom (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded (codeBytes i) (codeBase base i) cpu
  executeCode : ∀ i j, j < byteLength (codeBytes i) → X86.canonical (codeBase base i + BitVec.ofNat 64 j) = true ∧ authority.executable (codeBase base i + BitVec.ofNat 64 j)
  codeValid : ∀ i, (codeArea base i).Valid
  childPC : ∀ i, X86.canonical (codeBase base i) = true
  stackAvailable : 1264 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  input : Readable (inputArea cpu) authority
  returnSlot : Readable (returnArea cpu) authority
  exponent : Readable (exponentArea base) authority
  half : Readable (halfArea base) authority
  inverseLiteral : Readable (inverseExponent base) authority
  one : Readable (oneArea base) authority
  addLiteral : Readable (addPool base) authority
  pool : Readable (poolArea base) authority
  outputValid : (outputArea cpu).Valid
  stackRead : ∀ p, (frame cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  outputWrite : ∀ p, (outputArea cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  exclusiveShared : ∀ p, (Crypto.BlsFp2Sqrt.X86_64.scope base cpu).exclusive p → ¬
    ((∃ i, (codeArea base i).Contains p) ∨ constants base p ∨ (returnArea cpu).Contains p)
  alignedInput : (inputArea cpu).base.toNat % 8 = 0
  alignedOutput : (outputArea cpu).base.toNat % 8 = 0
  alignedExponent : (exponentArea base).base.toNat % 8 = 0
  alignedHalf : (halfArea base).base.toNat % 8 = 0
  alignedInverse : (inverseExponent base).base.toNat % 8 = 0
  alignedAdd : (addPool base).base.toNat % 8 = 0
  alignedPool : (poolArea base).base.toNat % 8 = 0
  exponentValue : (readLimbs cpu.mem (exponentArea base).base).value = BlsFpSqrt.exponent
  halfValue : (readLimbs cpu.mem (halfArea base).base).value = BlsFp6Mul.fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  inversePower : (readLimbs cpu.mem (inverseExponent base).base).value = modulus - 2
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = BlsFpPow.montgomeryOne
  addValue : readLimbs cpu.mem (addPool base).base = modulusWords
  modulusValue : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseValue : cpu.mem.readSize .q ((poolArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  imageFixed : ∀ i, Frozen authority (codeArea base i)
  exponentFixed : Frozen authority (exponentArea base)
  halfFixed : Frozen authority (halfArea base)
  inverseLiteralFixed : Frozen authority (inverseExponent base)
  oneFixed : Frozen authority (oneArea base)
  addLiteralFixed : Frozen authority (addPool base)
  poolFixed : Frozen authority (poolArea base)

theorem RootRoom.enter (h : RootRoom a.rip ra a) (args : CallArgs a t)
    (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (value : rootInput t = rhs x) :
    ∃ c : Resources a.rip, c.authority = ra ∧ c.cpu = t := by
  have stk : frame t = frame a := by rw [frame, frame, args.sp]
  have lnk : returnArea t = returnArea a := by rw [returnArea, returnArea, args.sp]
  have inp : inputArea t = inputArea a := by rw [inputArea, inputArea, args.first]
  have out : outputArea t = outputArea a := by rw [outputArea, outputArea, args.second]
  have poolSize : (poolArea a.rip).bytes = 56 := by
    unfold poolArea BlsFpPow.X86_64.Standard.poolArea
    cases build.adx <;> rfl
  have valid : BlsG2Neg.ValidCoordinate (rhs x) := by
    exact coordinate_valid (EthLib.Cryptography.Fp2.add (BlsFp2AddStandard.toFp2 (cubed x))
      (BlsFp2AddStandard.toFp2 twist))
  have ok := coeffs_valid value valid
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
    change (frame t).Contains p ∨ (outputArea t).Contains p at hit
    rw [stk, out] at hit
    exact hit
  · simp only [inputArea, native_limbs]
    exact ok

#print axioms RootRoom.enter

end Crypto.BlsG2Uncompress.X86_64
