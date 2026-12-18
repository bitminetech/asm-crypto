import Proofs.BlsSimpleSwu.X86Path
import Proofs.BlsFp2Inverse.X86Clipped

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
open Crypto.BlsG2Uncompress.X86_64 (CallArgs Preserved Frozen)
open Crypto.BlsFp2Inverse (inputArea outputArea)
open Crypto.BlsFp2Inverse.X86_64 hiding layout frame
open Crypto.BlsFp2Inverse.X86_64 renaming layout → invLayout, frame → invFrame
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp2Square.X86_64 (CanRead CanWrite)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure InvRoom (fast : Bool) (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  loadedCode : ∀ i, loaded (codeBytes fast i) (codeBase fast base i) cpu
  executeCode : ∀ i, ∀ j < byteLength (codeBytes fast i),
    canonical (codeBase fast base i + BitVec.ofNat 64 j) = true ∧
      authority.executable (codeBase fast base i + BitVec.ofNat 64 j)
  codeValid : ∀ i, (codeArea fast base i).Valid
  canonicalCallee : ∀ site, canonical (target fast site base) = true
  canonicalResume : ∀ site, canonical (resume site base) = true
  canonicalInversePower : canonical (codeBase fast base .power) = true
  canonicalPowerReturn : canonical (inverseAt fast base + 35#64) = true
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (invLayout cpu).input.toNat % 8 = 0
  outputAligned : (invLayout cpu).output.toNat % 8 = 0
  exponentAligned : (exponentArea fast base).base.toNat % 8 = 0
  poolAligned : (pool fast base).base.toNat % 8 = 0
  inputValid : (inputArea (invLayout cpu)).Valid
  outputValid : (outputArea (invLayout cpu)).Valid
  linkValid : (incomingReturn cpu).Valid
  inputOutput : (inputArea (invLayout cpu)).Disjoint (outputArea (invLayout cpu))
  inputStack : (inputArea (invLayout cpu)).Disjoint (invFrame cpu)
  outputStack : (outputArea (invLayout cpu)).Disjoint (invFrame cpu)
  noCodeWrite : ∀ p, (scope fast base cpu).exclusive p → ¬codeMember fast base p
  noConstantsWrite : ∀ p, (scope fast base cpu).exclusive p → ¬constants fast base p
  noLinkWrite : ∀ p, (scope fast base cpu).exclusive p → ¬(incomingReturn cpu).Contains p
  readInput : CanRead (inputArea (invLayout cpu)) authority
  readOutput : CanRead (outputArea (invLayout cpu)) authority
  writeOutput : CanWrite (outputArea (invLayout cpu)) authority
  readStack : CanRead (invFrame cpu) authority
  writeStack : CanWrite (invFrame cpu) authority
  readLink : CanRead (incomingReturn cpu) authority
  readExponent : Crypto.BlsFpMul.X86_64.Readable (exponentArea fast base) authority
  readOne : Crypto.BlsFpMul.X86_64.Readable (oneArea fast base) authority
  readPool : Crypto.BlsFpMul.X86_64.Readable (pool fast base) authority
  readAddPool : Crypto.BlsFpMul.X86_64.Readable (addPool fast base) authority
  readNegPool : Crypto.BlsFpMul.X86_64.Readable (negPool fast base) authority
  exponentMatch : (readLimbs cpu.mem (exponentArea fast base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (oneArea fast base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (pool fast base).base = modulusWords
  inverseMatch : cpu.mem.readSize .q ((pool fast base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addMatch : readLimbs cpu.mem (addPool fast base).base = modulusWords
  negMatch : readLimbs cpu.mem (negPool fast base).base = modulusWords
  fixedCode : ∀ i, Frozen authority (codeArea fast base i)
  fixedExponent : Frozen authority (exponentArea fast base)
  fixedOne : Frozen authority (oneArea fast base)
  fixedPool : Frozen authority (pool fast base)
  fixedAdd : Frozen authority (addPool fast base)
  fixedNeg : Frozen authority (negPool fast base)

theorem InvRoom.enter (h : InvRoom fast base ra a) (args : CallArgs a t) (pc : t.rip = base)
    (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (valid : (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical) :
    ∃ c : BlsFp2Inverse.X86_64.Resources fast base, c.authority = ra ∧ c.cpu = t := by
  have lay : invLayout t = invLayout a := by rw [invLayout,invLayout,args.sp,args.first,args.second]
  have stk : invFrame t = invFrame a := by rw [invFrame,invFrame,args.sp]
  have lnk : incomingReturn t = incomingReturn a := by rw [incomingReturn,incomingReturn,args.sp]
  have sc : scope fast base t = scope fast base a := by rw [scope,scope,lay,stk,lnk]
  refine ⟨{
    cpu := t
    authority := ra
    pc := pc
    live := live
    canonicalReturn := link
    canonical := valid
    loadedCode := fun i => st.code (h.codeValid i) (h.fixedCode i) (h.loadedCode i)
    executeCode := h.executeCode
    codeValid := h.codeValid
    canonicalCallee := h.canonicalCallee
    canonicalResume := h.canonicalResume
    canonicalInversePower := h.canonicalInversePower
    canonicalPowerReturn := h.canonicalPowerReturn
    stackAvailable := by simp only [args.sp]; exact h.stackAvailable
    stackAligned := by simp only [args.sp]; exact h.stackAligned
    inputAligned := by simp only [lay]; exact h.inputAligned
    outputAligned := by simp only [lay]; exact h.outputAligned
    exponentAligned := h.exponentAligned
    poolAligned := h.poolAligned
    inputValid := by simp only [lay]; exact h.inputValid
    outputValid := by simp only [lay]; exact h.outputValid
    linkValid := by simp only [lnk]; exact h.linkValid
    inputOutput := by simp only [lay]; exact h.inputOutput
    inputStack := by simp only [lay, stk]; exact h.inputStack
    outputStack := by simp only [lay, stk]; exact h.outputStack
    noCodeWrite := by simp only [sc]; exact h.noCodeWrite
    noConstantsWrite := by simp only [sc]; exact h.noConstantsWrite
    noLinkWrite := by simp only [lnk, sc]; exact h.noLinkWrite
    readInput := by simp only [lay]; exact h.readInput
    readOutput := by simp only [lay]; exact h.readOutput
    writeOutput := by simp only [lay]; exact h.writeOutput
    readStack := by simp only [stk]; exact h.readStack
    writeStack := by simp only [stk]; exact h.writeStack
    readLink := by simp only [lnk]; exact h.readLink
    readExponent := h.readExponent
    readOne := h.readOne
    readPool := h.readPool
    readAddPool := h.readAddPool
    readNegPool := h.readNegPool
    exponentMatch := (congrArg BlsFpNeg.Words.value (st.limbs _ h.readExponent.extent h.fixedExponent (by cases fast <;> exact (by decide : 48 ≤ 48)))).trans h.exponentMatch
    oneMatch := (congrArg BlsFpNeg.Words.value (st.limbs _ h.readOne.extent h.fixedOne (by cases fast <;> exact (by decide : 48 ≤ 48)))).trans h.oneMatch
    poolMatch := (st.limbs _ h.readPool.extent h.fixedPool (by cases fast <;> exact (by decide : 48 ≤ 56))).trans h.poolMatch
    inverseMatch := (st.word _ h.readPool.extent h.fixedPool 48 (by cases fast <;> exact Nat.le_refl 56)).trans h.inverseMatch
    addMatch := (st.limbs _ h.readAddPool.extent h.fixedAdd (by cases fast <;> exact (by decide : 48 ≤ 48))).trans h.addMatch
    negMatch := (st.limbs _ h.readNegPool.extent h.fixedNeg (by cases fast <;> exact (by decide : 48 ≤ 48))).trans h.negMatch }, rfl, rfl⟩

#print axioms InvRoom.enter

end Crypto.BlsSimpleSwu.X86_64
