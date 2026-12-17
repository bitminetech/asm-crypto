import Proofs.BlsG2Uncompress.X86AddPair

set_option maxRecDepth 25000
set_option maxHeartbeats 1050000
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

open Crypto.BlsFp2AddStandard.X86_64
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Add (Coefficients)

structure AddRoom (sha : Bool) (base : Val) (authority : Authority) (cpu : Cpu) : Prop where
  wrapperLoaded : loaded (Crypto.BlsFp2AddStandard.X86_64.bytes sha) base cpu
  scalarLoaded : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (childBase sha base) cpu
  wrapperExtent : (wrapperRegion base).Valid
  scalarExtent : (scalarRegion sha base).Valid
  poolExtent : (pool sha base).Valid
  stackExtent : (frame cpu).Valid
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
  stackLeft : (frame cpu).Disjoint (left cpu)
  stackRight : (frame cpu).Disjoint (right cpu)
  stackDst : (frame cpu).Disjoint (dst cpu)
  stackWrapper : (frame cpu).Disjoint (wrapperRegion base)
  stackScalar : (frame cpu).Disjoint (scalarRegion sha base)
  stackPool : (frame cpu).Disjoint (pool sha base)
  stackLink : (frame cpu).Disjoint (outerLink cpu)
  execWrapper : ∀ p, (wrapperRegion base).Contains p → X86.canonical p = true ∧ authority.executable p
  execScalar : ∀ p, (scalarRegion sha base).Contains p → X86.canonical p = true ∧ authority.executable p
  readLeft : ∀ p, (left cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readRight : ∀ p, (right cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readPool : ∀ p, (pool sha base).Contains p → X86.canonical p = true ∧ authority.readable p
  readFrame : ∀ p, (frame cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readLink : ∀ p, (outerLink cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  readOut : ∀ p, (dst cpu).Contains p → X86.canonical p = true ∧ authority.readable p
  writeFrame : ∀ p, (frame cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  writeOut : ∀ p, (dst cpu).Contains p → X86.canonical p = true ∧ authority.writable p
  modulusMatches : memoryWords cpu (pool sha base).base = modulusWords
  wrapperFixed : Frozen authority (wrapperRegion base)
  scalarFixed : Frozen authority (scalarRegion sha base)
  poolFixed : Frozen authority (pool sha base)
  twistFixed : Frozen authority (right cpu)
  literal : (readFp2 (byteView cpu.mem) (right cpu).base).bytes = twist

theorem AddRoom.literal_at (h : AddRoom fast base ra a) (args : CallArgs a t) (st : Preserved ra a t) :
    (readFp2 (byteView t.mem) (t.regs.get .rsi)).bytes = twist := by
  rw [args.second]
  have agree := Crypto.BlsFp6Neg.fp2_bytes_agree (base := (right a).base) (byteView t.mem) (byteView a.mem)
    h.rightExtent (fun p hit => by
      simp only [byteView, Arm64.Memory.ofFn]
      rw [st p (h.twistFixed p hit)])
  exact (congrArg (·.bytes) agree).trans h.literal

theorem AddRoom.enter (h : AddRoom fast a.rip ra a) (args : CallArgs a t)
    (third : t.regs.get .rdx = a.regs.get .rdx) (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (lhs : (readFp2 (byteView t.mem) (t.regs.get .rdi)).bytes = cubed x) :
    ∃ c : Call fast a.rip, c.authority = ra ∧ c.cpu = t := by
  have stk : frame t = frame a := by rw [frame, frame, args.sp]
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
    canonicalLeft := fp2_lanes (r := left t) lhs (cubed_valid x)
    canonicalRight := fp2_lanes (r := right t) (h.literal_at args st)
      (by rw [twist_eq]; exact coordinate_valid _) }, rfl, rfl⟩
  · cases fast <;> exact st.code h.wrapperExtent h.wrapperFixed h.wrapperLoaded
  · exact (st.limbs _ h.poolExtent h.poolFixed (by exact Nat.le_refl _)).trans h.modulusMatches

structure AddInputs (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) : Prop where
  room : AddRoom fast (CallSite.add.target fast base) ra (callSlots fast base .add a)
  call : CallAccess fast base .add ra a
  bounds : WorkBounds a

theorem Invoke.cube_at (h : Invoke fast base .add ra a s ev t) (value : coord a s 288 = cubed x) :
    (readFp2 (byteView t.mem) (t.regs.get .rdi)).bytes = cubed x := by
  simp only [h.child.step.first, CallSite.first, h.child.before.stack]
  exact (h.child.coord_eq 288 (by decide)).trans value

theorem Invoke.add_resources (h : Invoke fast base .add ra a s ev t)
    (p : AddInputs fast base ra a) (value : coord a s 288 = cubed x) :
    ∃ c : Call fast (CallSite.add.target fast base), c.authority = ra ∧ c.cpu = t :=
  p.room.enter h.child.slots (h.child.third (.inr rfl)) h.child.step.live h.kept h.link (h.cube_at value)

theorem AtChild.add_public (p : AtChild fast base .add a s u) (q : AtChild fast base .add b t v)
    (same : a.regs.get .rsp = b.regs.get .rsp) : SamePublic u v := by
  refine ⟨?_, ?_, ?_, ?_, p.step.link.trans q.step.link.symm⟩
  · rw [p.step.stack, q.step.stack, p.before.stack, q.before.stack, same]
  · simp only [left, p.step.first, q.step.first, CallSite.first, p.before.stack, q.before.stack, same]
  · simp only [right, p.step.second, q.step.second, CallSite.second, p.before.pc, q.before.pc]
  · simp only [dst, p.step.third, q.step.third, CallSite.third, p.before.stack, q.before.stack, same]

#print axioms AddRoom.literal_at
#print axioms AddRoom.enter
#print axioms Invoke.cube_at
#print axioms Invoke.add_resources
#print axioms AtChild.add_public

end Crypto.BlsG2Uncompress.X86_64
