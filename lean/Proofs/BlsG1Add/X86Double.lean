import Proofs.BlsG1Add.X86Start
import Proofs.BlsG1Double.X86Equal
import Proofs.BlsFp6Mul.X86Authority

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted restriction_subset Subset permits_weaken)

structure DoubleArrival {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = Image.double.address base
  live : s.ms = none
  stack : s.regs.get .rsp = (layout c.cpu).work - 8#64
  output : s.regs.get .rdi = (layout c.cpu).work+288#64
  input : s.regs.get .rsi = (layout c.cpu).first
  placed : Placed base s
  pool : Pool base s
  link : s.mem.readSize .q (s.regs.get .rsp) = resume base 792
  canonical : ∀ i, inputValue (layout c.cpu) (byteView s.mem) false i < modulus

private theorem link_slot {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    BlsG1Double.X86_64.linkRegion s = callSlot c.cpu := by
  unfold BlsG1Double.X86_64.linkRegion
  rw [entry.stack, ← call_base]
  rfl

private theorem nested_stack {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    BlsG1Double.X86_64.stackRegion s = slice (stackRegion c.cpu) 0 600 := by
  unfold BlsG1Double.X86_64.stackRegion
  rw [entry.stack]
  have address (x : Val) : x-776#64-8#64-600#64 = x-1384#64+0#64 := by bv_omega
  change Region.mk (c.cpu.regs.get .rsp-776#64-8#64-600#64) 600 =
    Region.mk (c.cpu.regs.get .rsp-1384#64+0#64) 600
  rw [address]

private theorem nested_output {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    pointRegion (BlsG1Double.X86_64.layout s).destination = slice (stackRegion c.cpu) 896 144 := by
  have address (x : Val) : x-776#64+288#64 = x-1384#64+896#64 := by bv_omega
  change Region.mk (s.regs.get .rdi) 144 = _
  rw [entry.output]
  exact congrArg (fun x => Region.mk x 144) (address (c.cpu.regs.get .rsp))

private theorem nested_pool (base : Val) : BlsG1Double.X86_64.poolRegion (Image.double.address base) =
    slice (poolRegion base) 0 56 := by
  have address (x : Val) : x + BitVec.ofInt 64 (-1184) + 67968#64 = x+66784#64+0#64 := by
    bv_omega
  exact congrArg (fun x => Region.mk x 56) (address base)

private theorem nested_image (base : Val) (r : BlsG1Double.X86_64.Image) :
    BlsG1Double.X86_64.imageRegion (Image.double.address base) r = imageRegion base (childImage r) := by
  unfold BlsG1Double.X86_64.imageRegion imageRegion
  have address : Image.address base (childImage r) = BlsG1Double.X86_64.Image.address (Image.double.address base) r := child_address base r
  rw [address]
  cases r <;> rfl

theorem weaken {a b : Authority} {base : Val} {s t : Cpu} {seen : List Event}
    (rights : Subset a b) (run : LinkedReplay (family base) a s seen t) :
    LinkedReplay (family base) b s seen t := by
  induction run with
  | nil => exact .nil _
  | step live fetch form observed grants _ ih =>
    exact .step live fetch form observed (permits_weaken rights grants) ih

theorem double_invocation {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    ∃ child : BlsG1Double.X86_64.Invocation (Image.double.address base),
      child.cpu = s ∧ child.authority = restrict c.authority (BlsG1Double.X86_64.scopeAt (Image.double.address base) s) := by
  let origin := Image.double.address base
  let sc := BlsG1Double.X86_64.scopeAt origin s
  have stack := nested_stack c entry
  have output := nested_output c entry
  have link := link_slot c entry
  have raw : (BlsG1Double.X86_64.layout s).source = (layout c.cpu).first := entry.input
  have sourceV : (pointRegion (BlsG1Double.X86_64.layout s).source).Valid := raw.symm ▸ c.sourceValid false
  have stackV : (BlsG1Double.X86_64.stackRegion s).Valid := by
    rw [stack]
    exact BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 600 ≤ 1384; decide) (by decide)
  have outV : (pointRegion (BlsG1Double.X86_64.layout s).destination).Valid := by
    rw [output]
    exact BlsFp12Conjugate.slice_valid _ _ _ c.stackValid (by change 1040 ≤ 1384; decide) (by decide)
  have poolV : (BlsG1Double.X86_64.poolRegion origin).Valid := by
    rw [nested_pool]
    exact BlsFp12Conjugate.slice_valid _ _ _ c.poolValid (by change 56 ≤ 104; decide) (by decide)
  have inStack (p : Val) (h : (BlsG1Double.X86_64.stackRegion s).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [stack] at h
    exact BlsFp12Conjugate.slice_inside _ _ _ c.stackValid (by change 600 ≤ 1384; decide) (by decide) _ h
  have inOut (p : Val) (h : (pointRegion (BlsG1Double.X86_64.layout s).destination).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [output] at h
    exact BlsFp12Conjugate.slice_inside _ _ _ c.stackValid (by change 1040 ≤ 1384; decide) (by decide) _ h
  have inPool (p : Val) (h : (BlsG1Double.X86_64.poolRegion origin).Contains p) :
      (poolRegion base).Contains p := by
    rw [nested_pool] at h
    exact BlsFp12Conjugate.slice_inside _ _ _ c.poolValid (by change 56 ≤ 104; decide) (by decide) _ h
  have sepSrc : (pointRegion (BlsG1Double.X86_64.layout s).destination).Disjoint
      (pointRegion (BlsG1Double.X86_64.layout s).source) :=
    fun p h => c.stackSource false p ⟨inOut p h.1, (by change (pointRegion (layout c.cpu).first).Contains p; rw [← raw]; exact h.2)⟩
  have poolAddress : (BlsG1Double.X86_64.poolRegion origin).base = (poolRegion base).base := by
    have same := congrArg Region.base (nested_pool base)
    simpa only [slice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same
  have modMatches : Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem)
      (BlsG1Double.X86_64.poolRegion origin).base = Crypto.BlsFpNeg.modulusWords := by
    rw [poolAddress]
    exact (words_view s (poolRegion base).base).symm.trans entry.pool.modulus
  have invMatches : s.mem.readSize .q ((BlsG1Double.X86_64.poolRegion origin).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse := by
    rw [poolAddress]
    exact entry.pool.inverse
  refine ⟨{
    cpu := s
    authority := restrict c.authority sc
    pc := entry.pc
    live := entry.live
    code := ?_
    codeExtent := fun r => (nested_image base r).symm ▸ c.codeExtent (childImage r)
    codeRights := ?_
    sourceValid := sourceV
    outputValid := outV
    stackValid := stackV
    poolValid := poolV
    linkValid := link.symm ▸ call_slot_valid c
    stackSource := fun p h => c.stackSource false p ⟨inStack p h.1, (by change (pointRegion (layout c.cpu).first).Contains p; rw [← raw]; exact h.2)⟩
    stackOutput := ?_
    stackLink := ?_
    stackPool := fun p h => c.stackPool p ⟨inStack p h.1, inPool p h.2⟩
    stackCode := fun r p h => c.stackCode (childImage r) p ⟨inStack p h.1, nested_image base r ▸ h.2⟩
    outLink := ?_
    outPool := fun p h => c.stackPool p ⟨inOut p h.1, inPool p h.2⟩
    outCode := fun r p h => c.stackCode (childImage r) p ⟨inOut p h.1, nested_image base r ▸ h.2⟩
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
    have inside := entry.placed.images (childImage r)
    have address : Image.address base (childImage r) = BlsG1Double.X86_64.Image.address origin r := child_address base r
    rw [address] at inside
    cases r <;> exact inside
  · intro r
    have prior := c.codeRights (childImage r)
    have fit := c.codeExtent (childImage r)
    have address : Image.address base (childImage r) = BlsG1Double.X86_64.Image.address origin r := child_address base r
    rw [address] at prior
    refine ⟨?_, fun p x w => prior.separate p x.1 w.1⟩
    intro i hi
    have h := prior.code i (by cases r <;> exact hi)
    exact ⟨h.1, h.2, .inl (.inl ⟨r, Crypto.ARM64.Imported.caller_region_contains_offset _
      ((nested_image base r).symm ▸ c.codeExtent (childImage r)) i hi⟩)⟩
  · rw [stack,output]
    exact slices_disjoint _ 0 600 896 144 c.stackValid (by decide) (by change _ ≤ 1384; decide) (by decide) (by decide)
  · rw [stack,link]
    exact slices_disjoint _ 0 600 600 8 c.stackValid (by decide) (by change _ ≤ 1384; decide) (by decide) (by decide)
  · rw [output,link]
    exact fun p h => slices_disjoint _ 600 8 896 144 c.stackValid
      (by decide) (by change _ ≤ 1384; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  · intro p hit
    have read := c.readSource false p (by change (pointRegion (layout c.cpu).first).Contains p; rw [← raw]; exact hit)
    exact ⟨read.1, read.2, .inl (.inr (.inr (.inr ⟨hit, fun bad => sepSrc p ⟨bad,hit⟩⟩)))⟩
  · intro p hit
    have read := c.readStack p (inStack p hit)
    exact ⟨read.1, read.2, .inr (.inr hit)⟩
  · intro p hit
    have read := c.readPool p (inPool p hit)
    exact ⟨read.1, read.2, .inl (.inr (.inl hit))⟩
  · intro p hit
    have read := call_slot_read c p (link ▸ hit)
    exact ⟨read.1, read.2, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have write := c.writeStack p (inStack p hit)
    exact ⟨write.1, write.2, .inr hit⟩
  · intro p hit
    have write := c.writeStack p (inOut p hit)
    exact ⟨write.1, write.2, .inl hit⟩
  · rw [show (BlsG1Double.X86_64.layout s).destination = s.regs.get .rdi from rfl, entry.output]
    have old := c.alignedStack
    change ((c.cpu.regs.get .rsp-776#64)+288#64).toNat % 8 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [entry.stack]
    have old := c.alignedStack
    change ((c.cpu.regs.get .rsp-776#64)-8#64).toNat % 16 = 8
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [entry.link]
    exact c.doubleResume
  · intro stage _
    obtain ⟨op,i,u,v⟩ := stage
    have additive : canonical (Image.add.address base) = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        ((c.codeRights .add).code 0 (by decide)).1
    have subtractive : canonical (Image.sub.address base) = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        ((c.codeRights .sub).code 0 (by decide)).1
    have multiplicative : canonical (Image.mul.address base) = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        ((c.codeRights .mul).code 0 (by decide)).1
    cases op with
    | add =>
      change canonical (BlsG1Double.X86_64.Image.add.address origin) = true
      have address : Image.add.address base = BlsG1Double.X86_64.Image.add.address origin :=
        child_address base .add
      exact address ▸ additive
    | sub =>
      change canonical (BlsG1Double.X86_64.Image.sub.address origin) = true
      have address : Image.sub.address base = BlsG1Double.X86_64.Image.sub.address origin :=
        child_address base .sub
      exact address ▸ subtractive
    | mul =>
      change canonical (BlsG1Double.X86_64.Image.mul.address origin) = true
      have address : Image.mul.address base = BlsG1Double.X86_64.Image.mul.address origin :=
        child_address base .mul
      exact address ▸ multiplicative
  · intro off listed
    have fit : off+5 < Crypto.Keccak256.byteLength (Image.double.bytes) :=
      List.all_eq_true.mp (by decide +kernel :
        BlsG1Double.x86Calls.all (fun i => decide (i+5 < Crypto.Keccak256.byteLength Image.double.bytes)) = true)
        off listed |> of_decide_eq_true
    exact ((c.codeRights .double).code _ fit).1
  · intro i
    change Crypto.BlsFp2Mul.fieldValue (byteView s.mem)
      ((BlsG1Double.X86_64.layout s).source + BitVec.ofNat 64 (48*i.val)) < modulus
    rw [raw]
    exact entry.canonical i

structure DoubleDone {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = resume base 792
  stack : t.regs.get .rsp = (layout c.cpu).work
  first : t.regs.get .rbx = s.regs.get .rbx
  second : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none
  value : BlsG1Double.pointValue (byteView t.mem) ((layout c.cpu).work+288#64) =
    BlsG1Double.reference (BlsG1Double.readPoint (byteView s.mem) (layout c.cpu).first)
  frame : ∀ p, ¬(slice (stackRegion c.cpu) 0 600).Contains p →
    ¬(pointRegion ((layout c.cpu).work+288#64)).Contains p → t.mem.read p = s.mem.read p

theorem run_double {base : Val} (c : Invocation base) {s : Cpu} (entry : DoubleArrival c s) :
    ∃ t events, LinkedReplay (family base) c.authority s events t ∧ DoubleDone c s t ∧
      ∃ (child : BlsG1Double.X86_64.Invocation (Image.double.address base)),
        child.cpu = s ∧ BlsG1Double.X86_64.Transcript child t events := by
  obtain ⟨child, origin, authority⟩ := double_invocation c entry
  subst s
  obtain ⟨t, events, run, transcript, effect⟩ := BlsG1Double.X86_64.serial child
  have localPath : LinkedReplay (family base) child.authority child.cpu events t := lift_double run
  have grants : Subset child.authority c.authority := by
    rw [authority]
    exact restriction_subset _ _
  have back : t.rip = resume base 792 := effect.caller.pc.trans entry.link
  have stack : t.regs.get .rsp = (layout c.cpu).work := by
    rw [effect.caller.stack, entry.stack, BitVec.sub_add_cancel]
  have value := effect.value
  change BlsG1Double.pointValue (byteView t.mem) (child.cpu.regs.get .rdi) =
    BlsG1Double.reference (BlsG1Double.readPoint (byteView child.cpu.mem) (child.cpu.regs.get .rsi)) at value
  rw [entry.output, entry.input] at value
  have first := effect.caller.saved (0 : Fin 6)
  have second := effect.caller.saved (1 : Fin 6)
  have output := effect.caller.saved (2 : Fin 6)
  refine ⟨t, events, weaken grants localPath, ⟨back, stack, first, second, output, effect.caller.live, value, ?_⟩,
    child, rfl, transcript⟩
  intro p stack output
  exact effect.outside p (by rwa [nested_stack c entry]) (by
    change ¬(pointRegion (child.cpu.regs.get .rdi)).Contains p
    rwa [entry.output])

end Crypto.BlsG1Add.X86_64
