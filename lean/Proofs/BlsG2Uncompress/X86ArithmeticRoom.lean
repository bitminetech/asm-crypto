import Proofs.BlsG2Uncompress.X86ArithmeticPair

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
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


open Crypto.Keccak256 (byteLength)

structure CallArgs (a t : Cpu) : Prop where
  pc : t.rip = a.rip
  sp : t.regs.get .rsp = a.regs.get .rsp
  first : t.regs.get .rdi = a.regs.get .rdi
  second : t.regs.get .rsi = a.regs.get .rsi

section
open Crypto.BlsFp2SquareStandard Crypto.BlsFp2SquareStandard.X86_64

structure SquareRoom (sha : Bool) (authority : Authority) (cpu : Cpu) : Prop where
  loaded : ∀ id : ImageId, Crypto.P256.ModAdd.X86_64.loaded (imageBytes sha id) (imageAddress sha cpu.rip id) cpu
  executeCode : ∀ id : ImageId, ∀ j < byteLength (imageBytes sha id),
    X86.canonical (imageAddress sha cpu.rip id + BitVec.ofNat 64 j) = true ∧ authority.executable (imageAddress sha cpu.rip id + BitVec.ofNat 64 j)
  codeValid : ∀ image : ImageId, (imageRegion sha cpu image).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  stackValid : (stackRegion cpu).Valid
  linkValid : (linkRegion cpu).Valid
  poolValid : ∀ op, (poolRegion sha cpu op).Valid
  stackCode : ∀ image : ImageId, (stackRegion cpu).Disjoint (imageRegion sha cpu image)
  outputCode : ∀ image : ImageId, (outputRegion cpu).Disjoint (imageRegion sha cpu image)
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion sha cpu op)
  outputLink : (outputRegion cpu).Disjoint (linkRegion cpu)
  outputPool : ∀ op, (outputRegion cpu).Disjoint (poolRegion sha cpu op)
  aliases : (outputRegion cpu).Disjoint (inputRegion cpu)
  readInput : CanRead (inputRegion cpu) authority
  readStack : CanRead (stackRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  readPool : ∀ op, CanRead (poolRegion sha cpu op) authority
  readLink : CanRead (linkRegion cpu) authority
  writeOutput : CanWrite (outputRegion cpu) authority
  /-- The last Fp addition reloads its own preliminary stores in coefficient one. -/
  reloadHigh : CanRead (Crypto.BlsFp2Mul.fieldRegion (cpu.regs.get .rsi + 48#64)) authority
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  localCanonical : ∀ site : Site, X86.canonical (x86Resume site cpu.rip) = true
  calleeCanonical : ∀ site : Site, X86.canonical (x86Callee site cpu.rip) = true
  modulusValue : ∀ op, readWords (byteView cpu.mem) (poolRegion sha cpu op).base = modulusWords
  inverseValue : cpu.mem.readSize .q ((poolRegion sha cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  imageFixed : ∀ i, Frozen authority (imageRegion sha cpu i)
  poolFixed : ∀ op, Frozen authority (poolRegion sha cpu op)

theorem SquareRoom.enter (h : SquareRoom fast ra a) (args : CallArgs a t)
    (live : t.ms = none) (st : Preserved ra a t)
    (inputCanonical : (readCoefficients t.mem (inputRegion t).base).canonical)
    (returnCanonical : X86.canonical (t.mem.readSize .q (linkRegion t).base) = true)
    : ∃ c : Resources fast a.rip, c.authority = ra ∧ c.cpu = t := by
  have img (id : ImageId) : imageRegion fast t id = imageRegion fast a id := by
    rw [imageRegion, imageRegion, args.pc]
  have pool (op : Operation) : poolRegion fast t op = poolRegion fast a op := by
    cases op <;> simp only [poolRegion, args.pc]
  have stk : stackRegion t = stackRegion a := by rw [stackRegion, stackRegion, args.sp]
  have lnk : linkRegion t = linkRegion a := by rw [linkRegion, linkRegion, args.sp]
  have input : inputRegion t = inputRegion a := by rw [inputRegion, inputRegion, args.first]
  have output : outputRegion t = outputRegion a := by rw [outputRegion, outputRegion, args.second]
  refine ⟨{
    cpu := t
    authority := ra
    pc := args.pc
    live := live
    loaded := by
      intro i
      rw [args.pc]
      exact st.code (h.codeValid i) (h.imageFixed i) (h.loaded i)
    executeCode := by simp only [args.pc]; exact h.executeCode
    codeValid := by simp only [img]; exact h.codeValid
    inputValid := by simp only [input]; exact h.inputValid
    outputValid := by simp only [output]; exact h.outputValid
    stackValid := by simp only [stk]; exact h.stackValid
    linkValid := by simp only [lnk]; exact h.linkValid
    poolValid := by simp only [pool]; exact h.poolValid
    stackCode := by simp only [img, stk]; exact h.stackCode
    outputCode := by simp only [img, output]; exact h.outputCode
    stackInput := by simp only [stk, input]; exact h.stackInput
    stackOutput := by simp only [stk, output]; exact h.stackOutput
    stackLink := by simp only [stk, lnk]; exact h.stackLink
    stackPool := by simp only [pool, stk]; exact h.stackPool
    outputLink := by simp only [lnk, output]; exact h.outputLink
    outputPool := by simp only [pool, output]; exact h.outputPool
    aliases := by simp only [input, output]; exact h.aliases
    readInput := by simp only [input]; exact h.readInput
    readStack := by simp only [stk]; exact h.readStack
    writeStack := by simp only [stk]; exact h.writeStack
    readPool := by simp only [pool]; exact h.readPool
    readLink := by simp only [lnk]; exact h.readLink
    writeOutput := by simp only [output]; exact h.writeOutput
    reloadHigh := by simp only [args.second]; exact h.reloadHigh
    inputAligned := by simp only [input]; exact h.inputAligned
    outputAligned := by simp only [output]; exact h.outputAligned
    stackAligned := by simp only [args.sp]; exact h.stackAligned
    localCanonical := by simp only [args.pc]; exact h.localCanonical
    calleeCanonical := by simp only [args.pc]; exact h.calleeCanonical
    inputCanonical := inputCanonical
    returnCanonical := returnCanonical
    modulusValue := ?_
    inverseValue := ?_ }, rfl, rfl⟩
  · intro op
    have fits : 48 ≤ (poolRegion fast a op).bytes := by cases fast <;> cases op <;> (first | exact Nat.le_refl _ | exact (by decide : 48 ≤ 56))
    rw [pool, ← native_limbs, st.limbs _ (h.poolValid op) (h.poolFixed op) fits, native_limbs]
    exact h.modulusValue op
  · have fits : 48 + 8 ≤ (poolRegion fast a .multiply).bytes := by cases fast <;> exact Nat.le_refl _
    rw [pool, st.word _ (h.poolValid _) (h.poolFixed _) 48 fits]
    exact h.inverseValue

end

section
open Crypto.BlsFp2MulStandard Crypto.BlsFp2MulStandard.X86_64

structure MulRoom (sha : Bool) (authority : Authority) (cpu : Cpu) : Prop where
  loaded : ∀ id : ImageId, Crypto.P256.ModAdd.X86_64.loaded (imageBytes sha id) (imageAddress sha cpu.rip id) cpu
  executeCode : ∀ id : ImageId, ∀ j < byteLength (imageBytes sha id),
    X86.canonical (imageAddress sha cpu.rip id + BitVec.ofNat 64 j) = true ∧ authority.executable (imageAddress sha cpu.rip id + BitVec.ofNat 64 j)
  codeValid : ∀ image : ImageId, (imageRegion sha cpu image).Valid
  leftValid : (leftRegion cpu).Valid
  rightValid : (rightRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  stackValid : (stackRegion cpu).Valid
  linkValid : (linkRegion cpu).Valid
  poolValid : ∀ op, (poolRegion sha cpu op).Valid
  stackCode : ∀ image : ImageId, (stackRegion cpu).Disjoint (imageRegion sha cpu image)
  outputCode : ∀ image : ImageId, (outputRegion cpu).Disjoint (imageRegion sha cpu image)
  stackLeft : (stackRegion cpu).Disjoint (leftRegion cpu)
  stackRight : (stackRegion cpu).Disjoint (rightRegion cpu)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion sha cpu op)
  outputLink : (outputRegion cpu).Disjoint (linkRegion cpu)
  outputPool : ∀ op, (outputRegion cpu).Disjoint (poolRegion sha cpu op)
  outputLeft : (outputRegion cpu).Disjoint (leftRegion cpu)
  outputRight : (outputRegion cpu).Disjoint (rightRegion cpu)
  readLeft : CanRead (leftRegion cpu) authority
  readRight : CanRead (rightRegion cpu) authority
  readStack : CanRead (stackRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  readPool : ∀ op, CanRead (poolRegion sha cpu op) authority
  readLink : CanRead (linkRegion cpu) authority
  writeOutput : CanWrite (outputRegion cpu) authority
  leftAligned : (leftRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  localCanonical : ∀ site : Site, X86.canonical (resume site cpu.rip) = true
  calleeCanonical : ∀ site : Site, X86.canonical (callee sha site cpu.rip) = true
  modulusValue : ∀ op, readWords (byteView cpu.mem) (poolRegion sha cpu op).base = modulusWords
  inverseValue : cpu.mem.readSize .q ((poolRegion sha cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  imageFixed : ∀ i, Frozen authority (imageRegion sha cpu i)
  poolFixed : ∀ op, Frozen authority (poolRegion sha cpu op)

theorem MulRoom.enter (h : MulRoom fast ra a) (args : CallArgs a t)
    (third : t.regs.get .rdx = a.regs.get .rdx)
    (live : t.ms = none) (st : Preserved ra a t)
    (leftCanonical : (readCoefficients t.mem (leftRegion t).base).canonical)
    (rightCanonical : (readCoefficients t.mem (rightRegion t).base).canonical)
    (returnCanonical : X86.canonical (t.mem.readSize .q (linkRegion t).base) = true)
    : ∃ c : Resources fast a.rip, c.authority = ra ∧ c.cpu = t := by
  have img (id : ImageId) : imageRegion fast t id = imageRegion fast a id := by
    rw [imageRegion, imageRegion, args.pc]
  have pool (op : Operation) : poolRegion fast t op = poolRegion fast a op := by
    cases op <;> simp only [poolRegion, args.pc]
  have stk : stackRegion t = stackRegion a := by rw [stackRegion, stackRegion, args.sp]
  have lnk : linkRegion t = linkRegion a := by rw [linkRegion, linkRegion, args.sp]
  have left : leftRegion t = leftRegion a := by rw [leftRegion, leftRegion, args.first]
  have right : rightRegion t = rightRegion a := by rw [rightRegion, rightRegion, args.second]
  have output : outputRegion t = outputRegion a := by rw [outputRegion, outputRegion, third]
  refine ⟨{
    cpu := t
    authority := ra
    pc := args.pc
    live := live
    loaded := by
      intro i
      rw [args.pc]
      exact st.code (h.codeValid i) (h.imageFixed i) (h.loaded i)
    executeCode := by simp only [args.pc]; exact h.executeCode
    codeValid := by simp only [img]; exact h.codeValid
    leftValid := by simp only [left]; exact h.leftValid
    rightValid := by simp only [right]; exact h.rightValid
    outputValid := by simp only [output]; exact h.outputValid
    stackValid := by simp only [stk]; exact h.stackValid
    linkValid := by simp only [lnk]; exact h.linkValid
    poolValid := by simp only [pool]; exact h.poolValid
    stackCode := by simp only [img, stk]; exact h.stackCode
    outputCode := by simp only [img, output]; exact h.outputCode
    stackLeft := by simp only [stk, left]; exact h.stackLeft
    stackRight := by simp only [stk, right]; exact h.stackRight
    stackOutput := by simp only [stk, output]; exact h.stackOutput
    stackLink := by simp only [stk, lnk]; exact h.stackLink
    stackPool := by simp only [pool, stk]; exact h.stackPool
    outputLink := by simp only [lnk, output]; exact h.outputLink
    outputPool := by simp only [pool, output]; exact h.outputPool
    outputLeft := by simp only [left, output]; exact h.outputLeft
    outputRight := by simp only [right, output]; exact h.outputRight
    readLeft := by simp only [left]; exact h.readLeft
    readRight := by simp only [right]; exact h.readRight
    readStack := by simp only [stk]; exact h.readStack
    writeStack := by simp only [stk]; exact h.writeStack
    readPool := by simp only [pool]; exact h.readPool
    readLink := by simp only [lnk]; exact h.readLink
    writeOutput := by simp only [output]; exact h.writeOutput
    leftAligned := by simp only [left]; exact h.leftAligned
    rightAligned := by simp only [right]; exact h.rightAligned
    outputAligned := by simp only [output]; exact h.outputAligned
    stackAligned := by simp only [args.sp]; exact h.stackAligned
    localCanonical := by simp only [args.pc]; exact h.localCanonical
    calleeCanonical := by simp only [args.pc]; exact h.calleeCanonical
    leftCanonical := leftCanonical
    rightCanonical := rightCanonical
    returnCanonical := returnCanonical
    modulusValue := ?_
    inverseValue := ?_ }, rfl, rfl⟩
  · intro op
    have fits : 48 ≤ (poolRegion fast a op).bytes := by cases fast <;> cases op <;> (first | exact Nat.le_refl _ | exact (by decide : 48 ≤ 56))
    rw [pool, ← native_limbs, st.limbs _ (h.poolValid op) (h.poolFixed op) fits, native_limbs]
    exact h.modulusValue op
  · have fits : 48 + 8 ≤ (poolRegion fast a .multiply).bytes := by cases fast <;> exact Nat.le_refl _
    rw [pool, st.word _ (h.poolValid _) (h.poolFixed _) 48 fits]
    exact h.inverseValue

end

#print axioms SquareRoom.enter
#print axioms MulRoom.enter

end Crypto.BlsG2Uncompress.X86_64
