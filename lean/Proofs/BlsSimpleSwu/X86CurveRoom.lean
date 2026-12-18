import Proofs.BlsSimpleSwu.X86Path
import Proofs.BlsSwuG.X86Ambient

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
open Crypto.BlsSwuG.X86_64 hiding layout frame incoming Path
open Crypto.BlsSwuG.X86_64 renaming layout → curveLayout, frame → curveFrame, incoming → curveLink
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

variable [profile : FeatureProfile]

structure CurveRoom (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  codeLoaded : ∀ i : BlsSwuG.X86_64.Image, loaded i.bytes (i.address cpu) cpu
  executeCode : ∀ i : BlsSwuG.X86_64.Image, ∀ j < byteLength i.bytes,
    canonical (i.address cpu + BitVec.ofNat 64 j) = true ∧ authority.executable (i.address cpu + BitVec.ofNat 64 j)
  codeValid : ∀ i : BlsSwuG.X86_64.Image, (i.region cpu).Valid
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : ∀ b, ((curveLayout cpu).inputBase b).toNat % 8 = 0
  outputAligned : (curveLayout cpu).resultBase.toNat % 8 = 0
  inputValid : ∀ b, (inputArea cpu b).Valid
  outputValid : (outputArea cpu).Valid
  incomingValid : (curveLink cpu).Valid
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  arithmeticMatch : ∀ op, readLimbs cpu.mem (arithmeticPool cpu op).base = modulusWords
  arithmeticInverse : cpu.mem.readSize .q ((arithmeticPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputOutput : ∀ b, (inputArea cpu b).Disjoint (outputArea cpu)
  inputStack : ∀ b, (inputArea cpu b).Disjoint (curveFrame cpu)
  outputStack : (outputArea cpu).Disjoint (curveFrame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  readInput : ∀ b, Read (inputArea cpu b) authority
  readStack : Read (curveFrame cpu) authority
  writeStack : Write (curveFrame cpu) authority
  readOutput : Read (outputArea cpu) authority
  writeOutput : Write (outputArea cpu) authority
  readIncoming : Read (curveLink cpu) authority
  readConstants : ∀ p, constants cpu p → canonical p = true ∧ authority.readable p
  fixedCode : ∀ i : BlsSwuG.X86_64.Image, Frozen authority (i.region cpu)
  fixedPool : ∀ op, Frozen authority (arithmeticPool cpu op)

theorem curve_addr (pc : t.rip = a.rip) (i : BlsSwuG.X86_64.Image) : i.address t = i.address a := by
  cases i <;> simp only [BlsSwuG.X86_64.Image.address,anchor,pc]

theorem curve_pool (pc : t.rip = a.rip) (op : BlsFp2MulStandard.Operation) :
    arithmeticPool t op = arithmeticPool a op := by
  cases op <;> simp only [arithmeticPool,BlsFp2MulStandard.X86_64.poolRegion,anchor,pc]

theorem CurveRoom.enter (h : CurveRoom base ra a) (args : CallArgs a t) (pc : t.rip = base)
    (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (valid : BlsSwuG.canonicalInputs (inputValue t)) :
    ∃ c : Ambient.Call base, c.authority = ra ∧ c.cpu = t := by
  have lay : curveLayout t = curveLayout a := by rw [curveLayout,curveLayout,args.sp,args.first,args.second,args.pc,curveFrame,curveFrame,args.sp]
  have stk : curveFrame t = curveFrame a := by rw [curveFrame,curveFrame,args.sp]
  have lnk : curveLink t = curveLink a := by rw [curveLink,curveLink,args.sp]
  have reg (i : BlsSwuG.X86_64.Image) : i.region t = i.region a := by rw [BlsSwuG.X86_64.Image.region,BlsSwuG.X86_64.Image.region,curve_addr args.pc]
  have eq (b : Bool) : inputArea t b = inputArea a b := by rw [inputArea,inputArea,lay]
  have out : outputArea t = outputArea a := by rw [outputArea,outputArea,lay]
  have cons : constants t = constants a := by
    funext p; simp only [constants,curve_pool args.pc]
  have sc : scope t = scope a := by simp only [scope,reg,cons,lnk,eq,out,stk]
  refine ⟨{
    cpu := t
    authority := ra
    pc := pc
    live := live
    returnCanonical := link
    parameters := valid
    codeLoaded := by
      intro i; rw [curve_addr args.pc]
      exact st.code (h.codeValid i) (h.fixedCode i) (h.codeLoaded i)
    executeCode := by simp only [curve_addr args.pc]; exact h.executeCode
    codeValid := by simp only [reg]; exact h.codeValid
    stackAvailable := by simp only [args.sp]; exact h.stackAvailable
    stackAligned := by simp only [args.sp]; exact h.stackAligned
    inputAligned := by simp only [lay]; exact h.inputAligned
    outputAligned := by simp only [lay]; exact h.outputAligned
    inputValid := by simp only [eq]; exact h.inputValid
    outputValid := by simp only [out]; exact h.outputValid
    incomingValid := by simp only [lnk]; exact h.incomingValid
    arithmeticValid := by simp only [curve_pool args.pc]; exact h.arithmeticValid
    arithmeticMatch := by
      intro op; rw [curve_pool args.pc]
      exact (st.limbs _ (h.arithmeticValid op) (h.fixedPool op) (by
        cases op <;> first | exact Nat.le_refl 48 | (simp only [arithmeticPool, BlsFp2MulStandard.X86_64.poolRegion]; split <;> exact (by decide : 48 ≤ 56)))).trans (h.arithmeticMatch op)
    arithmeticInverse := by
      rw [curve_pool args.pc]
      exact (st.word _ (h.arithmeticValid .multiply) (h.fixedPool .multiply) 48 (by
        simp only [arithmeticPool, BlsFp2MulStandard.X86_64.poolRegion]; split <;> exact Nat.le_refl 56)).trans h.arithmeticInverse
    inputOutput := by simp only [eq, out]; exact h.inputOutput
    inputStack := by simp only [stk, eq]; exact h.inputStack
    outputStack := by simp only [stk, out]; exact h.outputStack
    separated := by simp only [sc]; exact h.separated
    canonicalTarget := h.canonicalTarget
    canonicalLink := h.canonicalLink
    readInput := by simp only [eq]; exact h.readInput
    readStack := by simp only [stk]; exact h.readStack
    writeStack := by simp only [stk]; exact h.writeStack
    readOutput := by simp only [out]; exact h.readOutput
    writeOutput := by simp only [out]; exact h.writeOutput
    readIncoming := by simp only [lnk]; exact h.readIncoming
    readConstants := by simp only [cons]; exact h.readConstants }, rfl, rfl⟩

#print axioms curve_addr
#print axioms curve_pool
#print axioms CurveRoom.enter

end Crypto.BlsSimpleSwu.X86_64
