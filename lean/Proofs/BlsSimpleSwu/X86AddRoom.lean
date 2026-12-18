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
open Crypto.BlsG2Uncompress.X86_64 (CallArgs Preserved Frozen)
open Crypto.BlsFp2AddStandard.X86_64 (childBase wrapperRegion scalarRegion pool outerLink left right dst Call)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg (modulusWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure AddRoom (sha : Bool) (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  wrapperLoaded : loaded (Crypto.BlsFp2AddStandard.X86_64.bytes sha) base cpu
  scalarLoaded : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (childBase sha base) cpu
  wrapperExtent : (wrapperRegion base).Valid
  scalarExtent : (scalarRegion sha base).Valid
  poolExtent : (pool sha base).Valid
  stackExtent : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Valid
  leftExtent : (left cpu).Valid
  rightExtent : (right cpu).Valid
  dstExtent : (dst cpu).Valid
  linkExtent : (outerLink cpu).Valid
  stackNoWrap : 32 ≤ (cpu.regs.get .rsp).toNat
  alignedSP : (cpu.regs.get .rsp).toNat % 16 = 8
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  alignedOut : (dst cpu).base.toNat % 8 = 0
  outputLeft : (dst cpu).Disjoint (left cpu)
  outputRight : (dst cpu).Disjoint (right cpu)
  outputWrapper : (dst cpu).Disjoint (wrapperRegion base)
  outputScalar : (dst cpu).Disjoint (scalarRegion sha base)
  outputPool : (dst cpu).Disjoint (pool sha base)
  outputLink : (dst cpu).Disjoint (outerLink cpu)
  stackLeft : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Disjoint (left cpu)
  stackRight : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Disjoint (right cpu)
  stackDst : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Disjoint (dst cpu)
  stackWrapper : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Disjoint (wrapperRegion base)
  stackScalar : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Disjoint (scalarRegion sha base)
  stackPool : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Disjoint (pool sha base)
  stackLink : (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Disjoint (outerLink cpu)
  execWrapper : ∀ p, (wrapperRegion base).Contains p → X86.canonical p = true ∧ authority.executable p
  execScalar : ∀ p, (scalarRegion sha base).Contains p → X86.canonical p = true ∧ authority.executable p
  readLeft : ∀ p, (left cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readRight : ∀ p, (right cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readPool : ∀ p, (pool sha base).Contains p → X86.canonical p = true ∧ authority.readable p
  readFrame : ∀ p, (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readLink : ∀ p, (outerLink cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readOut : ∀ p, (dst cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  writeFrame : ∀ p, (Crypto.BlsFp2AddStandard.X86_64.frame cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  writeOut : ∀ p, (dst cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  modulusMatches : memoryWords cpu (pool sha base).base = modulusWords
  wrapperFixed : Frozen authority (wrapperRegion base)
  scalarFixed : Frozen authority (scalarRegion sha base)
  poolFixed : Frozen authority (pool sha base)

theorem AddRoom.enter (h : AddRoom fast a.rip ra a) (args : CallArgs a t)
    (third : t.regs.get .rdx = a.regs.get .rdx) (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (lhs : (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical)
    (rhs : (readFp2 (byteView t.mem) (t.regs.get .rsi)).canonical) :
    ∃ c : Call fast a.rip, c.authority = ra ∧ c.cpu = t := by
  have stk : Crypto.BlsFp2AddStandard.X86_64.frame t = Crypto.BlsFp2AddStandard.X86_64.frame a := by rw [Crypto.BlsFp2AddStandard.X86_64.frame, Crypto.BlsFp2AddStandard.X86_64.frame, args.sp]
  have lnk : outerLink t = outerLink a := by rw [outerLink, outerLink, args.sp]
  have l : left t = left a := by rw [left, left, args.first]
  have r : right t = right a := by rw [right, right, args.second]
  have d : dst t = dst a := by rw [dst, dst, third]
  refine ⟨{
    cpu := t
    authority := ra
    pc := args.pc
    live := live
    wrapperLoaded := ?_
    scalarLoaded := st.code h.scalarExtent h.scalarFixed h.scalarLoaded
    wrapperExtent := h.wrapperExtent
    scalarExtent := h.scalarExtent
    poolExtent := h.poolExtent
    stackExtent := by simp only [stk]; exact h.stackExtent
    leftExtent := by simp only [l]; exact h.leftExtent
    rightExtent := by simp only [r]; exact h.rightExtent
    dstExtent := by simp only [d]; exact h.dstExtent
    linkExtent := by simp only [lnk]; exact h.linkExtent
    stackNoWrap := by simp only [args.sp]; exact h.stackNoWrap
    alignedSP := by simp only [args.sp]; exact h.alignedSP
    alignedLeft := by simp only [l]; exact h.alignedLeft
    alignedRight := by simp only [r]; exact h.alignedRight
    alignedOut := by simp only [d]; exact h.alignedOut
    outputLeft := by simp only [l, d]; exact h.outputLeft
    outputRight := by simp only [r, d]; exact h.outputRight
    outputWrapper := by simp only [d]; exact h.outputWrapper
    outputScalar := by simp only [d]; exact h.outputScalar
    outputPool := by simp only [d]; exact h.outputPool
    outputLink := by simp only [lnk, d]; exact h.outputLink
    stackLeft := by simp only [stk, l]; exact h.stackLeft
    stackRight := by simp only [stk, r]; exact h.stackRight
    stackDst := by simp only [stk, d]; exact h.stackDst
    stackWrapper := by simp only [stk]; exact h.stackWrapper
    stackScalar := by simp only [stk]; exact h.stackScalar
    stackPool := by simp only [stk]; exact h.stackPool
    stackLink := by simp only [stk, lnk]; exact h.stackLink
    execWrapper := h.execWrapper
    execScalar := h.execScalar
    readLeft := by simp only [l]; exact h.readLeft
    readRight := by simp only [r]; exact h.readRight
    readPool := h.readPool
    readFrame := by simp only [stk]; exact h.readFrame
    readLink := by simp only [lnk]; exact h.readLink
    readOut := by simp only [d]; exact h.readOut
    writeFrame := by simp only [stk]; exact h.writeFrame
    writeOut := by simp only [d]; exact h.writeOut
    canonicalReturn := link
    modulusMatches := ?_
    canonicalLeft := by
      change (readFp2 (byteView t.mem) (left t).base).canonical at lhs
      rw [BlsG2Uncompress.X86_64.fp2_read] at lhs
      intro hi; cases hi; exact lhs.1; exact lhs.2
    canonicalRight := by
      change (readFp2 (byteView t.mem) (right t).base).canonical at rhs
      rw [BlsG2Uncompress.X86_64.fp2_read] at rhs
      intro hi; cases hi; exact rhs.1; exact rhs.2 }, rfl, rfl⟩
  · cases fast <;> exact st.code h.wrapperExtent h.wrapperFixed h.wrapperLoaded
  · exact (st.limbs _ h.poolExtent h.poolFixed (by exact Nat.le_refl _)).trans h.modulusMatches

#print axioms AddRoom.enter

end Crypto.BlsSimpleSwu.X86_64
