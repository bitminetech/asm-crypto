import Proofs.BlsG2Add.X86Start
import Proofs.BlsG2Double.X86Equal
import Proofs.BlsFp6Mul.X86Authority

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 13360000

namespace Crypto.BlsG2Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted restriction_subset Subset permits_weaken)

structure DoubleArrival {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = (base + BitVec.ofInt 64 x86DoubleDelta)
  live : s.ms = none
  stack : s.regs.get .rsp = (layout c.cpu).work - 8#64
  output : s.regs.get .rdi = (layout c.cpu).work
  input : s.regs.get .rsi = (layout c.cpu).first
  placed : Placed c.cpu s
  pool : Context base s
  link : s.mem.readSize .q (s.regs.get .rsp) = base+1260#64
  canonical : ∀ i, BlsFp6Mul.reduced (inputValue (layout c.cpu) (byteView s.mem) false i)

private theorem link_slot {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    BlsG2Double.X86_64.linkRegion s = callSlot c.cpu := by
  unfold BlsG2Double.X86_64.linkRegion
  rw [entry.stack, ← call_base]
  rfl

theorem nested_double_stack {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    BlsG2Double.X86_64.stackRegion s = slice (stackRegion c.cpu) 576 760 := by
  unfold BlsG2Double.X86_64.stackRegion
  rw [entry.stack]
  have address (x : Val) : x-1112#64-8#64-760#64 = x-2456#64+576#64 := by bv_omega
  change Region.mk (c.cpu.regs.get .rsp-1112#64-8#64-760#64) 760 =
    Region.mk (c.cpu.regs.get .rsp-2456#64+576#64) 760
  rw [address]

private theorem nested_output {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    pointRegion (BlsG2Double.X86_64.layout s).destination = slice (stackRegion c.cpu) 1344 288 := by
  have address (x : Val) : x-1112#64 = x-2456#64+1344#64 := by bv_omega
  change Region.mk (s.regs.get .rdi) 288 = _
  rw [entry.output]
  exact congrArg (fun x => Region.mk x 288) (address (c.cpu.regs.get .rsp))

private theorem nested_image {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s)
    (r : BlsG2Double.X86_64.Image) :
    BlsG2Double.X86_64.imageRegion s r = imageRegion c.cpu (.child r) := by
  cases r with
  | wrapper => simp [BlsG2Double.X86_64.imageRegion,imageRegion,Image.addr,Image.bytes,
      BlsG2Double.X86_64.Image.addr,doubleAnchor,entry.pc,c.pc]
  | multiply r => cases r <;> simp [BlsG2Double.X86_64.imageRegion,imageRegion,Image.addr,Image.bytes,
      BlsG2Double.X86_64.Image.addr,BlsFp2Mul.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,entry.pc,c.pc]
  | addition r => cases r <;> simp [BlsG2Double.X86_64.imageRegion,imageRegion,Image.addr,Image.bytes,
      BlsG2Double.X86_64.Image.addr,BlsFp2Add.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,entry.pc,c.pc]
  | subtract r => cases r <;> simp [BlsG2Double.X86_64.imageRegion,imageRegion,Image.addr,Image.bytes,
      BlsG2Double.X86_64.Image.addr,BlsFp2Sub.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,entry.pc,c.pc]
  | square r => cases r <;> simp [BlsG2Double.X86_64.imageRegion,imageRegion,Image.addr,Image.bytes,
      BlsG2Double.X86_64.Image.addr,BlsFp2Square.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,entry.pc,c.pc]

theorem double_invocation {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    ∃ child : BlsG2Double.X86_64.Invocation ((base + BitVec.ofInt 64 x86DoubleDelta)),
      child.cpu = s ∧ child.authority = restrict c.authority (BlsG2Double.X86_64.scopeAt ((base + BitVec.ofInt 64 x86DoubleDelta)) s) := by
  let origin := (base + BitVec.ofInt 64 x86DoubleDelta)
  let sc := BlsG2Double.X86_64.scopeAt origin s
  have stack := nested_double_stack c entry
  have output := nested_output c entry
  have link := link_slot c entry
  have raw : (BlsG2Double.X86_64.layout s).source = (layout c.cpu).first := entry.input
  have sourceV : (pointRegion (BlsG2Double.X86_64.layout s).source).Valid := raw.symm ▸ c.sourceValid false
  have stackV : (BlsG2Double.X86_64.stackRegion s).Valid := by
    rw [stack]
    exact BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 1336 ≤ 2456; decide) (by decide)
  have outV : (pointRegion (BlsG2Double.X86_64.layout s).destination).Valid := by
    rw [output]
    exact BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 1632 ≤ 2456; decide) (by decide)
  have poolV : (BlsG2Double.X86_64.poolRegion origin).Valid := c.poolValid
  have inStack (p : Val) (h : (BlsG2Double.X86_64.stackRegion s).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [stack] at h
    exact BlsFp12Conjugate.slice_inside _ _ _ c.stackValid (by change 1336 ≤ 2456; decide) (by decide) _ h
  have inOut (p : Val) (h : (pointRegion (BlsG2Double.X86_64.layout s).destination).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [output] at h
    exact BlsFp12Conjugate.slice_inside _ _ _ c.stackValid (by change 1632 ≤ 2456; decide) (by decide) _ h
  have sepSrc : (pointRegion (BlsG2Double.X86_64.layout s).destination).Disjoint
      (pointRegion (BlsG2Double.X86_64.layout s).source) :=
    fun p h => c.stackSource false p ⟨inOut p h.1, (by change (pointRegion (layout c.cpu).first).Contains p; rw [← raw]; exact h.2)⟩
  have modMatches : Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem)
      (BlsG2Double.X86_64.poolRegion origin).base = Crypto.BlsFpNeg.modulusWords := entry.pool.modulus
  have invMatches : s.mem.readSize .q ((BlsG2Double.X86_64.poolRegion origin).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse := entry.pool.inverse
  refine ⟨{
    cpu := s
    authority := restrict c.authority sc
    pc := entry.pc
    live := entry.live
    code := ?_
    codeExtent := fun r => (nested_image c entry r).symm ▸ c.codeExtent (.child r)
    wx := fun p h w => c.wx p h.1 w.1
    codeRights := ?_
    sourceValid := sourceV
    outputValid := outV
    stackValid := stackV
    poolValid := poolV
    linkValid := link.symm ▸ call_slot_valid c
    stackSource := fun p h => c.stackSource false p ⟨inStack p h.1, (by change (pointRegion (layout c.cpu).first).Contains p; rw [← raw]; exact h.2)⟩
    stackOutput := ?_
    stackLink := ?_
    stackPool := fun p h => c.stackPool p ⟨inStack p h.1, h.2⟩
    stackCode := fun r p h => c.stackCode (.child r) p ⟨inStack p h.1, nested_image c entry r ▸ h.2⟩
    outLink := ?_
    outPool := fun p h => c.stackPool p ⟨inOut p h.1, h.2⟩
    outCode := fun r p h => c.stackCode (.child r) p ⟨inOut p h.1, nested_image c entry r ▸ h.2⟩
    aliases := .inr sepSrc
    readSource := ?_
    readStack := ?_
    readPool := ?_
    readLink := ?_
    writeStack := ?_
    writeOutput := ?_
    alignedSource := raw.symm ▸ c.alignedSource false
    alignedOutput := ?_
    alignedStack := ?_
    returnCanonical := ?_
    calleeCanonical := ?_
    resumeCanonical := ?_
    canonicalInput := ?_
    modulusMatches := modMatches
    inverseMatches := invMatches
    scopeAuthority := restricted c.authority sc
  }, rfl, rfl⟩
  · intro r
    have location : r.addr s = (Image.child r).addr c.cpu := congrArg Region.base (nested_image c entry r)
    rw [location]
    exact entry.placed.images (.child r)
  · intro r
    have same := nested_image c entry r
    have location := congrArg Region.base same
    have prior := c.codeRights (.child r)
    change r.addr s = (Image.child r).addr c.cpu at location
    rw [location]
    refine ⟨?_, fun p x w => prior.separate p x.1 w.1⟩
    intro i hi
    have h := prior.code i hi
    rw [← location] at h
    rw [← location]
    exact ⟨h.1,h.2,.inl (.inl ⟨r,Crypto.ARM64.Imported.caller_region_contains_offset _
      (same.symm ▸ c.codeExtent (.child r)) i hi⟩)⟩
  · rw [stack,output]
    exact slices_disjoint _ 576 760 1344 288 c.stackValid (by decide) (by change _ ≤ 2456; decide) (by decide) (by decide)
  · rw [stack,link]
    exact slices_disjoint _ 576 760 1336 8 c.stackValid (by decide) (by change _ ≤ 2456; decide) (by decide) (by decide)
  · rw [output,link]
    exact fun p h => slices_disjoint _ 1336 8 1344 288 c.stackValid
      (by decide) (by change _ ≤ 2456; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  · intro p hit
    have read := c.readSource false p (by change (pointRegion (layout c.cpu).first).Contains p; rw [← raw]; exact hit)
    exact ⟨read.1, read.2, .inl (.inr (.inr (.inr ⟨hit, fun bad => sepSrc p ⟨bad,hit⟩⟩)))⟩
  · intro p hit
    have read := c.readStack p (inStack p hit)
    exact ⟨read.1, read.2, .inr (.inr hit)⟩
  · intro p hit
    have read := c.readPool p hit
    exact ⟨read.1, read.2, .inl (.inr (.inl hit))⟩
  · intro p hit
    have whole := slice_inside _ _ _ c.stackValid (by change 1344 ≤ 2456; decide) (by decide) p (link ▸ hit)
    have read := c.readStack p whole
    exact ⟨read.1, read.2, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have write := c.writeStack p (inStack p hit)
    exact ⟨write.1, write.2, .inr hit⟩
  · intro p hit
    have write := c.writeStack p (inOut p hit)
    exact ⟨write.1, write.2, .inl hit⟩
  · rw [show (BlsG2Double.X86_64.layout s).destination = s.regs.get .rdi from rfl, entry.output]
    have old := c.alignedStack
    change (c.cpu.regs.get .rsp-1112#64).toNat % 8 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [entry.stack]
    have old := c.alignedStack
    change ((c.cpu.regs.get .rsp-1112#64)-8#64).toNat % 16 = 8
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [entry.link]
    exact c.doubleReturnCanonical
  · intro stage _
    have calleeOK (r : BlsG2Double.X86_64.Image) (positive : 0 < Crypto.Keccak256.byteLength r.bytes) :
        canonical ((Image.child r).addr c.cpu) = true := by
      have h := ((c.codeRights (.child r)).code 0 positive).1
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using h
    cases same : BlsG2Double.callee stage with
    | mul => simpa only [BlsG2Double.X86_64.calleeAddress,same,Image.addr,
        BlsG2Double.X86_64.Image.addr,BlsFp2Mul.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,c.pc] using
          calleeOK (.multiply .wrapper) (by decide +kernel)
    | add => simpa only [BlsG2Double.X86_64.calleeAddress,same,Image.addr,
        BlsG2Double.X86_64.Image.addr,BlsFp2Add.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,c.pc] using
          calleeOK (.addition .wrapper) (by decide +kernel)
    | sub => simpa only [BlsG2Double.X86_64.calleeAddress,same,Image.addr,
        BlsG2Double.X86_64.Image.addr,BlsFp2Sub.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,c.pc] using
          calleeOK (.subtract .wrapper) (by decide +kernel)
    | square => simpa only [BlsG2Double.X86_64.calleeAddress,same,Image.addr,
        BlsG2Double.X86_64.Image.addr,BlsFp2Square.X86_64.Image.address,BlsG2Double.X86_64.anchor,doubleAnchor,c.pc] using
          calleeOK (.square .wrapper) (by decide +kernel)
  · intro off listed
    have fit : off+5 < Crypto.Keccak256.byteLength BlsG2Double.X86_64.wrapperBytes :=
      List.all_eq_true.mp (by decide +kernel :
        BlsG2Double.x86Calls.all (fun i => decide (i+5 < Crypto.Keccak256.byteLength BlsG2Double.X86_64.wrapperBytes)) = true)
        off listed |> of_decide_eq_true
    have code := ((c.codeRights (.child .wrapper)).code _ fit).1
    simpa only [BlsG2Double.X86_64.resume, Image.addr,doubleAnchor,c.pc] using code
  · intro i
    unfold BlsG2Double.inputValue BlsG2Double.inputSlot
    rw [raw]
    exact entry.canonical i

end Crypto.BlsG2Add.X86_64
