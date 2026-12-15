import Proofs.BlsG1Affine.X86Inverse
import Proofs.BlsFpMul.X86StandardEqual
import Proofs.BlsFpMul.X86ADXEqual

namespace Crypto.BlsG1Affine.X86_64

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)

private def mulBase (s : Cpu) := s.rip + BitVec.ofInt 64 x86MultiplyDelta

private theorem field_code_access [FeatureProfile] {base : Val} (c : Invocation base) (p : Val)
    (member : ((Image.field .multiply).region c.cpu).Contains p) :
    canonical p = true ∧ c.authority.executable p := by
  let image := Image.field .multiply
  let address := image.address c.cpu
  have span : address.toNat ≤ p.toNat ∧ p.toNat < address.toNat + Crypto.Keccak256.byteLength image.bytes := member
  have delta : p.toNat - address.toNat < Crypto.Keccak256.byteLength image.bytes := by omega
  have logicalAddress : address + BitVec.ofNat 64 (p.toNat - address.toNat) = p := by
    apply BitVec.eq_of_toNat_eq
    have distance : p.toNat - address.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt distance,
      Nat.add_sub_of_le span.1, Nat.mod_eq_of_lt p.isLt]
  exact logicalAddress ▸ (c.codeRights image).code _ delta

private theorem mul_stack {start s : Cpu} {site : Site} {off} (entry : Entered start s site off) :
    Crypto.BlsFpMul.X86_64.StandardCall.stackRegion s = regionSlice (frame start) 944 64 := by
  unfold Crypto.BlsFpMul.X86_64.StandardCall.stackRegion Crypto.BlsFpMul.X86_64.StandardCall.savedBase
  rw [entry.sp]
  change (⟨start.regs.get .rsp - 200#64 - 8#64 - 56#64, 64⟩ : Region) =
    ⟨start.regs.get .rsp - 1208#64 + 944#64, 64⟩
  have same (stack : Val) : stack - 200#64 - 8#64 - 56#64 = stack - 1208#64 + 944#64 := by bv_omega
  rw [same]

private theorem mul_child [FeatureProfile] {base : Val} (c : Invocation base) {s : Cpu} {site : Site} {off}
    (entry : Entered c.cpu s site off) (p : Val)
    (hit : (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion s).Contains p) : (layout c.cpu).child.Contains p := by
  rw [mul_stack entry] at hit
  rw [child_slice]
  have same : regionSlice (frame c.cpu) 944 64 = regionSlice (regionSlice (frame c.cpu) 0 1008) 944 64 := by
    simp [regionSlice]
  rw [same] at hit
  exact regionSlice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1008 ≤ 1208; decide))
    (by decide : 944 + 64 ≤ 1008) p hit

private theorem scratch_inside (s : Cpu) (p : Val) (hit : (Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion s).Contains p) :
    (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion s).Contains p := by
  have h : (Crypto.BlsFpMul.X86_64.StandardCall.savedBase s).toNat ≤ p.toNat ∧ p.toNat < (Crypto.BlsFpMul.X86_64.StandardCall.savedBase s).toNat + 56 := hit
  change (Crypto.BlsFpMul.X86_64.StandardCall.savedBase s).toNat ≤ p.toNat ∧ p.toNat < (Crypto.BlsFpMul.X86_64.StandardCall.savedBase s).toNat + 64
  exact ⟨h.1, by have := h.2; omega⟩

namespace Baseline

local instance : FeatureProfile := ⟨false⟩

open Crypto.BlsFpMul.X86_64.StandardCall (callScope resultRegion leftRegion rightRegion scratchRegion linkRegion
  codeRegion poolRegion savedBase readLimbs constantWord pack_words Readable)

private theorem pool_location (s : Cpu) :
    poolRegion (mulBase s) = Crypto.BlsFpInverse.X86_64.Standard.poolArea false (inverseBase s) := by
  have loc := field_multiply s
  change Crypto.BlsFpInverse.X86_64.Standard.multiplyAt false (inverseBase s) = mulBase s at loc
  exact congrArg poolRegion loc.symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
noncomputable def multiply_invocation {base : Val} (c : Invocation base) {s : Cpu}
    (dst lhs rhs : Operand) {off : Nat} (entry : Entered c.cpu s ⟨dst, .multiply lhs rhs⟩ off)
    (ctx : Context c.cpu s) (member : (⟨dst, .multiply lhs rhs⟩, off) ∈ stages)
    (apartA : dst ≠ lhs) (apartB : dst ≠ rhs)
    (writable : dst.buffer ≠ .input) (useL : lhs.buffer ≠ .output) (useR : rhs.buffer ≠ .output)
    (ready : reduced (read (layout c.cpu) s.mem rhs)) : Crypto.BlsFpMul.X86_64.StandardCall.Invocation (mulBase c.cpu) := by
  let valid := valid_layout c
  let m := mulBase c.cpu
  let borrow := callScope m s
  let authority := childAuthority c.authority borrow
  have loc : (.field .multiply : Image).region c.cpu = codeRegion m := by
    change (⟨(fieldFamily c.cpu).address .multiply, Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86Instructions⟩ : Region) = codeRegion m
    rw [field_multiply]
    rfl
  have x0 : resultRegion s = dst.area (layout c.cpu) := by unfold resultRegion; rw [entry.arg2 dst rfl]; rfl
  have x1 : leftRegion s = lhs.area (layout c.cpu) := by unfold leftRegion; rw [entry.arg0 lhs rfl]; rfl
  have x2 : rightRegion s = rhs.area (layout c.cpu) := by unfold rightRegion; rw [entry.arg1 rhs rfl]; rfl
  have scratch (p : Val) (h : (scratchRegion s).Contains p) :=
    child_inside c p (mul_child c entry p (scratch_inside s p h))
  have scratchExcept (op : Operand) (p : Val) (h : (scratchRegion s).Contains p) :
      ¬(op.area (layout c.cpu)).Contains p :=
    fun member => Operand.outsideChild valid member (mul_child c entry p (scratch_inside s p h))
  have src_read (op : Operand) (usable : op.buffer ≠ .output)
      (which : op = lhs ∨ op = rhs) : Readable (op.area (layout c.cpu)) authority := by
    refine ⟨op.valid valid, ?_⟩
    intro p h
    have grant := read_operand c op usable p h
    refine ⟨grant.1, grant.2, ?_⟩
    by_cases aliases : (resultRegion s).Contains p
    · exact .inr (.inl aliases)
    · refine .inl (.inr (.inr (.inr ⟨?_, aliases⟩)))
      rcases which with rfl | rfl
      · exact .inl (x1.symm ▸ h)
      · exact .inr (x2.symm ▸ h)
  have stable := constant_fields c ctx
  refine {
    cpu := s
    authority := authority
    pc := entry.pc
    live := entry.live
    code := ?_
    stackAligned := nested_stack_aligned c entry
    leftAligned := x1.symm ▸ operand_aligned c lhs
    rightAligned := x2.symm ▸ operand_aligned c rhs
    resultAligned := x0.symm ▸ operand_aligned c dst
    poolAligned := by rw [pool_location]; exact c.poolAligned
    codeExtent := loc ▸ c.codeValid (.field .multiply)
    codeAccess := fun p h =>
      let grant := field_code_access c p (loc.symm ▸ h)
      ⟨grant.1, grant.2, .inl (.inl h)⟩
    executableReadOnly := fun p x w => c.wx p x.1 w.1
    left := x1.symm ▸ src_read lhs useL (.inl rfl)
    right := x2.symm ▸ src_read rhs useR (.inr rfl)
    pool := ?_
    stackExtent := by rw [mul_stack entry]; exact regionSlice_valid _ _ _ (frame_valid c) (by change 944 + 64 ≤ 1208; decide)
    stackResult := fun p h => Operand.outsideChild valid (x0 ▸ h.2) (mul_child c entry p h.1)
    scratch := ?_
    scratchWrite := fun p h => let ok := c.writeStack p (scratch p h); ⟨ok.1, ok.2, .inr h⟩
    scratchLeft := fun p h => scratchExcept lhs p h.1 (x1 ▸ h.2)
    scratchRight := fun p h => scratchExcept rhs p h.1 (x2 ▸ h.2)
    scratchPool := fun p h => c.separated p (.inr (scratch p h.1)) (.inr (.inl (.inr (.inr (pool_location c.cpu ▸ h.2)))))
    link := ?_
    resultExtent := x0.symm ▸ dst.valid valid
    resultWrite := fun p h => let ok := write_operand c dst writable p (x0 ▸ h); ⟨ok.1, ok.2, .inl h⟩
    permissions := child_scoped _ _
    returnCanonical := continuation_canonical c entry member
    modulusImage := ?_
    inverseImage := ?_
    leftAlias := by rw [x0, x1]; exact Operand.disjoint valid apartA
    rightAlias := by rw [x0, x2]; exact Operand.disjoint valid apartB
    rightBound := by rw [x2]; exact ready }
  · have mapped := ctx.mapped (.field .multiply)
    change Crypto.X86_64.FieldReplay.loaded Crypto.BlsFpMul.Standard.x86Instructions ((fieldFamily c.cpu).address .multiply) s at mapped
    rw [field_multiply] at mapped
    exact mapped
  · refine ⟨(pool_location c.cpu).symm ▸ c.poolValid, ?_⟩
    intro p h
    have access := c.readConstants p (.inr (.inr (pool_location c.cpu ▸ h)))
    exact ⟨access.1, access.2, .inl (.inr (.inl h))⟩
  · refine ⟨?_, fun p h => let access := c.readStack p (scratch p h); ⟨access.1, access.2, .inr (.inr h)⟩⟩
    have eq : scratchRegion s = regionSlice (Crypto.BlsFpMul.X86_64.StandardCall.stackRegion s) 0 56 := by
      unfold scratchRegion Crypto.BlsFpMul.X86_64.StandardCall.stackRegion regionSlice
      rw [BitVec.add_zero]
    rw [eq]
    apply regionSlice_valid _ _ _ _ (by decide : 0 + 56 ≤ 64)
    rw [mul_stack entry]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 944 + 64 ≤ 1208; decide)
  · refine ⟨?_, ?_⟩
    · unfold linkRegion
      rw [link_slice entry]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1208; decide)
    · intro p h
      have access := c.readStack p (child_inside c p (link_inside entry p h))
      exact ⟨access.1, access.2, .inl (.inr (.inr (.inl h)))⟩
  · change readLimbs s.mem (poolRegion m).base = _
    rw [pool_location]
    exact stable.2.2.1.trans c.poolMatch
  · unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change s.mem.readSize .q ((poolRegion m).base + 48#64) = _
    rw [pool_location]
    exact stable.2.2.2.trans c.inverseMatch

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem multiply_run {base : Val} (c : Invocation base) {s : Cpu}
    (dst a b : Operand) {off : Nat} (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off)
    (ctx : Context c.cpu s) (member : (⟨dst, .multiply a b⟩, off) ∈ stages)
    (apartA : dst ≠ a) (apartB : dst ≠ b)
    (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (ready : reduced (read (layout c.cpu) s.mem b)) :
    ∃ events, events.length = Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length ∧
      events = Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s ∧
      ChildResult c s (execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s) ⟨dst, .multiply a b⟩ events := by
  let inner := multiply_invocation c dst a b entry ctx member apartA apartB writable useA useB ready
  let out := execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s
  have effect := Crypto.BlsFpMul.X86_64.StandardCall.native_result s (mulBase c.cpu) inner.inputs inner.stackExtent
    inner.resultExtent inner.stackResult inner.returnCanonical
  have pc : s.rip = mulBase c.cpu + BitVec.ofNat 64 0 := by simpa using inner.pc
  obtain ⟨events, replay⟩ := Crypto.BlsFpMul.X86_64.StandardCall.fragment_replay
    Crypto.BlsFpMul.X86_64.StandardCall.image_checked pc inner.code inner.codeRights
    (Crypto.BlsFpMul.X86_64.StandardCall.call_grants inner.inputs inner.dataRights) effect.live
  have asField : Crypto.BlsFpMul.X86_64.StandardCall.Replay ((fieldFamily c.cpu).address .multiply)
      inner.authority s Crypto.BlsFpMul.X86_64.StandardCall.stagedCode events out := by
    rw [field_multiply]
    exact replay
  have exactPath := field_widen (field_multiply_baseline asField)
  have path : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.field exactPath (.nil _)
  have x0 := entry.arg2 dst rfl
  have x1 := entry.arg0 a rfl
  have x2 := entry.arg1 b rfl
  have write : Crypto.BlsFp2Mul.FieldWrite (byteView (Crypto.BlsFpMul.X86_64.StandardCall.afterSave s).mem)
      (byteView out.mem) (dst.address (layout c.cpu))
      (Crypto.BlsFpMul.X86_64.StandardCall.accumWords (Crypto.BlsFpMul.X86_64.StandardCall.reducedState s)) := by
    rw [effect.memory, x0]
    exact Crypto.BlsFp2Mul.FieldWrite.of_store _ _ _ (dst.valid (valid_layout c))
  have outside (p : Val) (noChild : ¬(layout c.cpu).child.Contains p)
      (noDst : ¬(dst.area (layout c.cpu)).Contains p) : (byteView out.mem).cells p = (byteView s.mem).cells p := by
    have noScratch : ¬(scratchRegion s).Contains p := fun h => noChild (mul_child c entry p (scratch_inside s p h))
    exact (write.outside p noDst).trans (Crypto.BlsFpMul.X86_64.StandardCall.pushed_byte s p
      (caller_outside_delta _ inner.scratch.extent p noScratch))
  have after := ctx.advance (c := c) (fun p held => outside p
    (fun child => held (.inr (child_inside c p child)))
    (fun write => held (output_exclusive c dst writable p write)))
  have kept (r : Fin 6) : out.regs.get (savedReg r) = s.regs.get (savedReg r) := by
    fin_cases r
    all_goals first | exact effect.rbx | exact effect.rbp | exact effect.r12 | exact effect.r13 | exact effect.r14 | exact effect.r15
  refine ⟨events, replay.event_count, replay.observes, ⟨path, after, ⟨?_, ?_⟩, outside,
    effect.returns, effect.stack, kept, effect.live⟩⟩
  · have number := effect.value
    have left := inner.leftWord
    have right := inner.rightWord
    change Crypto.BlsFpMul.X86_64.StandardCall.wordsAt (Crypto.BlsFpMul.X86_64.StandardCall.afterSave s).mem (s.regs.get .rdi) =
      Crypto.BlsFpMul.X86_64.StandardCall.wordsAt s.mem (s.regs.get .rdi) at left
    change Crypto.BlsFpMul.X86_64.StandardCall.wordsAt (Crypto.BlsFpMul.X86_64.StandardCall.afterSave s).mem (s.regs.get .rsi) =
      Crypto.BlsFpMul.X86_64.StandardCall.wordsAt s.mem (s.regs.get .rsi) at right
    rw [left, right, pack_words, pack_words, x1, x2] at number
    unfold read
    rw [limbs_view, write.result]
    exact number
  · exact fun op apart => preserved_read (valid_layout c) apart.symm outside

private theorem multiplier_public {base base' : Val} (same : base = base')
    {s t : Cpu} (a : Crypto.BlsFpMul.X86_64.StandardCall.Inputs s base)
    (b : Crypto.BlsFpMul.X86_64.StandardCall.Inputs t base') (publics : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers s t) :
    Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode s =
    Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode t := by
  cases same
  exact Crypto.BlsFpMul.X86_64.StandardCall.public_trace a b publics

set_option maxRecDepth 15000 in
theorem multiply_pair {base : Val} (c d : Invocation base) {s t : Cpu}
    (dst a b : Operand) {off : Nat} (left : Entered c.cpu s ⟨dst, .multiply a b⟩ off)
    (right : Entered d.cpu t ⟨dst, .multiply a b⟩ off) (ctxL : Context c.cpu s) (ctxR : Context d.cpu t)
    (member : (⟨dst, .multiply a b⟩, off) ∈ stages)
    (apartA : dst ≠ a) (apartB : dst ≠ b) (writable : dst.buffer ≠ .input)
    (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (leftReady : reduced (read (layout c.cpu) s.mem b)) (rightReady : reduced (read (layout d.cpu) t.mem b))
    (shared : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length ∧
      ChildResult c s outL ⟨dst, .multiply a b⟩ events ∧ ChildResult d t outR ⟨dst, .multiply a b⟩ events := by
  obtain ⟨e, size, observedL, proofL⟩ := multiply_run c dst a b left ctxL member apartA apartB writable useA useB leftReady
  obtain ⟨f, _, observedR, proofR⟩ := multiply_run d dst a b right ctxR member apartA apartB writable useA useB rightReady
  have caller := c.pc.trans d.pc.symm
  have sameBase : mulBase c.cpu = mulBase d.cpu := congrArg (· + BitVec.ofInt 64 x86MultiplyDelta) caller
  have sharedEntry : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers s t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [left.sp, right.sp, shared]
    · rw [left.arg2 dst rfl, right.arg2 dst rfl, shared]
    · rw [left.arg0 a rfl, right.arg0 a rfl, shared]
    · rw [left.arg1 b rfl, right.arg1 b rfl, shared]
  have mirrored := multiplier_public sameBase
    (multiply_invocation c dst a b left ctxL member apartA apartB writable useA useB leftReady).inputs
    (multiply_invocation d dst a b right ctxR member apartA apartB writable useA useB rightReady).inputs sharedEntry
  have traces := observedL.trans (mirrored.trans observedR.symm)
  exact ⟨_, _, _, size.le, proofL, traces.symm ▸ proofR⟩

end Baseline

namespace Accelerated

local instance : FeatureProfile := ⟨true⟩

open Crypto.BlsFpMul.X86_64.ADX (callScope resultRegion leftRegion rightRegion scratchRegion linkRegion
  codeRegion poolRegion savedBase readLimbs constantWord pack_words Readable)

private theorem pool_location (s : Cpu) :
    poolRegion (mulBase s) = Crypto.BlsFpInverse.X86_64.Standard.poolArea true (inverseBase s) := by
  have loc := field_multiply s
  change Crypto.BlsFpInverse.X86_64.Standard.multiplyAt true (inverseBase s) = mulBase s at loc
  exact congrArg poolRegion loc.symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
noncomputable def multiply_invocation {base : Val} (c : Invocation base) {s : Cpu}
    (dst lhs rhs : Operand) {off : Nat} (entry : Entered c.cpu s ⟨dst, .multiply lhs rhs⟩ off)
    (ctx : Context c.cpu s) (member : (⟨dst, .multiply lhs rhs⟩, off) ∈ stages)
    (apartA : dst ≠ lhs) (apartB : dst ≠ rhs)
    (writable : dst.buffer ≠ .input) (useL : lhs.buffer ≠ .output) (useR : rhs.buffer ≠ .output)
    (ready : reduced (read (layout c.cpu) s.mem rhs)) : Crypto.BlsFpMul.X86_64.ADX.Invocation (mulBase c.cpu) := by
  let valid := valid_layout c
  let m := mulBase c.cpu
  let borrow := callScope m s
  let authority := childAuthority c.authority borrow
  have loc : (.field .multiply : Image).region c.cpu = codeRegion m := by
    change (⟨(fieldFamily c.cpu).address .multiply, Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions⟩ : Region) = codeRegion m
    rw [field_multiply]
    rfl
  have x0 : resultRegion s = dst.area (layout c.cpu) := by unfold resultRegion; rw [entry.arg2 dst rfl]; rfl
  have x1 : leftRegion s = lhs.area (layout c.cpu) := by unfold leftRegion; rw [entry.arg0 lhs rfl]; rfl
  have x2 : rightRegion s = rhs.area (layout c.cpu) := by unfold rightRegion; rw [entry.arg1 rhs rfl]; rfl
  have scratch (p : Val) (h : (scratchRegion s).Contains p) :=
    child_inside c p (mul_child c entry p (scratch_inside s p h))
  have scratchExcept (op : Operand) (p : Val) (h : (scratchRegion s).Contains p) :
      ¬(op.area (layout c.cpu)).Contains p :=
    fun member => Operand.outsideChild valid member (mul_child c entry p (scratch_inside s p h))
  have src_read (op : Operand) (usable : op.buffer ≠ .output)
      (which : op = lhs ∨ op = rhs) : Readable (op.area (layout c.cpu)) authority := by
    refine ⟨op.valid valid, ?_⟩
    intro p h
    have grant := read_operand c op usable p h
    refine ⟨grant.1, grant.2, ?_⟩
    by_cases aliases : (resultRegion s).Contains p
    · exact .inr (.inl aliases)
    · refine .inl (.inr (.inr (.inr ⟨?_, aliases⟩)))
      rcases which with rfl | rfl
      · exact .inl (x1.symm ▸ h)
      · exact .inr (x2.symm ▸ h)
  have stable := constant_fields c ctx
  refine {
    cpu := s
    authority := authority
    pc := entry.pc
    live := entry.live
    code := ?_
    stackAligned := nested_stack_aligned c entry
    leftAligned := x1.symm ▸ operand_aligned c lhs
    rightAligned := x2.symm ▸ operand_aligned c rhs
    resultAligned := x0.symm ▸ operand_aligned c dst
    poolAligned := by rw [pool_location]; exact c.poolAligned
    codeExtent := loc ▸ c.codeValid (.field .multiply)
    codeAccess := fun p h =>
      let grant := field_code_access c p (loc.symm ▸ h)
      ⟨grant.1, grant.2, .inl (.inl h)⟩
    executableReadOnly := fun p x w => c.wx p x.1 w.1
    left := x1.symm ▸ src_read lhs useL (.inl rfl)
    right := x2.symm ▸ src_read rhs useR (.inr rfl)
    pool := ?_
    stackExtent := by rw [show Crypto.BlsFpMul.X86_64.ADX.stackRegion s = regionSlice (frame c.cpu) 944 64 from mul_stack entry]; exact regionSlice_valid _ _ _ (frame_valid c) (by change 944 + 64 ≤ 1208; decide)
    stackResult := fun p h => Operand.outsideChild valid (x0 ▸ h.2) (mul_child c entry p h.1)
    scratch := ?_
    scratchWrite := fun p h => let ok := c.writeStack p (scratch p h); ⟨ok.1, ok.2, .inr h⟩
    scratchLeft := fun p h => scratchExcept lhs p h.1 (x1 ▸ h.2)
    scratchRight := fun p h => scratchExcept rhs p h.1 (x2 ▸ h.2)
    scratchPool := fun p h => c.separated p (.inr (scratch p h.1)) (.inr (.inl (.inr (.inr (pool_location c.cpu ▸ h.2)))))
    link := ?_
    resultExtent := x0.symm ▸ dst.valid valid
    resultWrite := fun p h => let ok := write_operand c dst writable p (x0 ▸ h); ⟨ok.1, ok.2, .inl h⟩
    permissions := child_scoped _ _
    returnCanonical := continuation_canonical c entry member
    modulusImage := ?_
    inverseImage := ?_
    leftAlias := by rw [x0, x1]; exact Operand.disjoint valid apartA
    rightAlias := by rw [x0, x2]; exact Operand.disjoint valid apartB
    rightBound := by rw [x2]; exact ready }
  · have mapped := ctx.mapped (.field .multiply)
    change Crypto.X86_64.FieldReplay.loaded Crypto.BlsFpMul.Standard.x86ADXInstructions ((fieldFamily c.cpu).address .multiply) s at mapped
    rw [field_multiply] at mapped
    exact mapped
  · refine ⟨(pool_location c.cpu).symm ▸ c.poolValid, ?_⟩
    intro p h
    have access := c.readConstants p (.inr (.inr (pool_location c.cpu ▸ h)))
    exact ⟨access.1, access.2, .inl (.inr (.inl h))⟩
  · refine ⟨?_, fun p h => let access := c.readStack p (scratch p h); ⟨access.1, access.2, .inr (.inr h)⟩⟩
    have eq : scratchRegion s = regionSlice (Crypto.BlsFpMul.X86_64.ADX.stackRegion s) 0 56 := by
      unfold scratchRegion Crypto.BlsFpMul.X86_64.ADX.stackRegion regionSlice
      rw [BitVec.add_zero]
    rw [eq]
    apply regionSlice_valid _ _ _ _ (by decide : 0 + 56 ≤ 64)
    rw [show Crypto.BlsFpMul.X86_64.ADX.stackRegion s = regionSlice (frame c.cpu) 944 64 from mul_stack entry]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 944 + 64 ≤ 1208; decide)
  · refine ⟨?_, ?_⟩
    · unfold linkRegion
      rw [link_slice entry]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1208; decide)
    · intro p h
      have access := c.readStack p (child_inside c p (link_inside entry p h))
      exact ⟨access.1, access.2, .inl (.inr (.inr (.inl h)))⟩
  · change readLimbs s.mem (poolRegion m).base = _
    rw [pool_location]
    exact stable.2.2.1.trans c.poolMatch
  · unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change s.mem.readSize .q ((poolRegion m).base + 48#64) = _
    rw [pool_location]
    exact stable.2.2.2.trans c.inverseMatch

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem multiply_run {base : Val} (c : Invocation base) {s : Cpu}
    (dst a b : Operand) {off : Nat} (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off)
    (ctx : Context c.cpu s) (member : (⟨dst, .multiply a b⟩, off) ∈ stages)
    (apartA : dst ≠ a) (apartB : dst ≠ b)
    (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (ready : reduced (read (layout c.cpu) s.mem b)) :
    ∃ events, events.length = Crypto.BlsFpMul.X86_64.ADX.stagedCode.length ∧
      events = Crypto.BlsFpMul.X86_64.ADX.observe Crypto.BlsFpMul.X86_64.ADX.stagedCode s ∧
      ChildResult c s (execute Crypto.BlsFpMul.X86_64.ADX.stagedCode s) ⟨dst, .multiply a b⟩ events := by
  let inner := multiply_invocation c dst a b entry ctx member apartA apartB writable useA useB ready
  let out := execute Crypto.BlsFpMul.X86_64.ADX.stagedCode s
  have effect := Crypto.BlsFpMul.X86_64.ADX.native_result s (mulBase c.cpu) inner.inputs inner.stackExtent
    inner.resultExtent inner.stackResult inner.returnCanonical
  have pc : s.rip = mulBase c.cpu + BitVec.ofNat 64 0 := by simpa using inner.pc
  obtain ⟨events, replay⟩ := Crypto.BlsFpMul.X86_64.ADX.fragment_replay
    Crypto.BlsFpMul.X86_64.ADX.image_checked pc inner.code inner.codeRights
    (Crypto.BlsFpMul.X86_64.ADX.call_grants inner.inputs inner.dataRights) effect.live
  have asField : Crypto.BlsFpMul.X86_64.ADX.Replay ((fieldFamily c.cpu).address .multiply)
      inner.authority s Crypto.BlsFpMul.X86_64.ADX.stagedCode events out := by
    rw [field_multiply]
    exact replay
  have exactPath := field_widen (field_multiply_adx asField)
  have path : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.field exactPath (.nil _)
  have x0 := entry.arg2 dst rfl
  have x1 := entry.arg0 a rfl
  have x2 := entry.arg1 b rfl
  have write : Crypto.BlsFp2Mul.FieldWrite (byteView (Crypto.BlsFpMul.X86_64.ADX.afterSave s).mem)
      (byteView out.mem) (dst.address (layout c.cpu))
      (Crypto.BlsFpMul.X86_64.ADX.accumWords (Crypto.BlsFpMul.X86_64.ADX.reducedState s)) := by
    rw [effect.memory, x0]
    exact Crypto.BlsFp2Mul.FieldWrite.of_store _ _ _ (dst.valid (valid_layout c))
  have outside (p : Val) (noChild : ¬(layout c.cpu).child.Contains p)
      (noDst : ¬(dst.area (layout c.cpu)).Contains p) : (byteView out.mem).cells p = (byteView s.mem).cells p := by
    have noScratch : ¬(scratchRegion s).Contains p := fun h => noChild (mul_child c entry p (scratch_inside s p h))
    exact (write.outside p noDst).trans (Crypto.BlsFpMul.X86_64.ADX.pushed_byte s p
      (caller_outside_delta _ inner.scratch.extent p noScratch))
  have after := ctx.advance (c := c) (fun p held => outside p
    (fun child => held (.inr (child_inside c p child)))
    (fun write => held (output_exclusive c dst writable p write)))
  have kept (r : Fin 6) : out.regs.get (savedReg r) = s.regs.get (savedReg r) := by
    fin_cases r
    all_goals first | exact effect.rbx | exact effect.rbp | exact effect.r12 | exact effect.r13 | exact effect.r14 | exact effect.r15
  refine ⟨events, replay.event_count, replay.observes, ⟨path, after, ⟨?_, ?_⟩, outside,
    effect.returns, effect.stack, kept, effect.live⟩⟩
  · have number := effect.value
    have left := inner.leftWord
    have right := inner.rightWord
    change Crypto.BlsFpMul.X86_64.ADX.wordsAt (Crypto.BlsFpMul.X86_64.ADX.afterSave s).mem (s.regs.get .rdi) =
      Crypto.BlsFpMul.X86_64.ADX.wordsAt s.mem (s.regs.get .rdi) at left
    change Crypto.BlsFpMul.X86_64.ADX.wordsAt (Crypto.BlsFpMul.X86_64.ADX.afterSave s).mem (s.regs.get .rsi) =
      Crypto.BlsFpMul.X86_64.ADX.wordsAt s.mem (s.regs.get .rsi) at right
    rw [left, right, pack_words, pack_words, x1, x2] at number
    unfold read
    rw [limbs_view, write.result]
    exact number
  · exact fun op apart => preserved_read (valid_layout c) apart.symm outside

private theorem multiplier_public {base base' : Val} (same : base = base')
    {s t : Cpu} (a : Crypto.BlsFpMul.X86_64.ADX.Inputs s base)
    (b : Crypto.BlsFpMul.X86_64.ADX.Inputs t base') (publics : Crypto.BlsFpMul.X86_64.ADX.PublicPointers s t) :
    Crypto.BlsFpMul.X86_64.ADX.observe Crypto.BlsFpMul.X86_64.ADX.stagedCode s =
    Crypto.BlsFpMul.X86_64.ADX.observe Crypto.BlsFpMul.X86_64.ADX.stagedCode t := by
  cases same
  exact Crypto.BlsFpMul.X86_64.ADX.public_trace a b publics

set_option maxRecDepth 15000 in
theorem multiply_pair {base : Val} (c d : Invocation base) {s t : Cpu}
    (dst a b : Operand) {off : Nat} (left : Entered c.cpu s ⟨dst, .multiply a b⟩ off)
    (right : Entered d.cpu t ⟨dst, .multiply a b⟩ off) (ctxL : Context c.cpu s) (ctxR : Context d.cpu t)
    (member : (⟨dst, .multiply a b⟩, off) ∈ stages)
    (apartA : dst ≠ a) (apartB : dst ≠ b) (writable : dst.buffer ≠ .input)
    (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (leftReady : reduced (read (layout c.cpu) s.mem b)) (rightReady : reduced (read (layout d.cpu) t.mem b))
    (shared : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ Crypto.BlsFpMul.X86_64.ADX.stagedCode.length ∧
      ChildResult c s outL ⟨dst, .multiply a b⟩ events ∧ ChildResult d t outR ⟨dst, .multiply a b⟩ events := by
  obtain ⟨e, size, observedL, proofL⟩ := multiply_run c dst a b left ctxL member apartA apartB writable useA useB leftReady
  obtain ⟨f, _, observedR, proofR⟩ := multiply_run d dst a b right ctxR member apartA apartB writable useA useB rightReady
  have caller := c.pc.trans d.pc.symm
  have sameBase : mulBase c.cpu = mulBase d.cpu := congrArg (· + BitVec.ofInt 64 x86MultiplyDelta) caller
  have sharedEntry : Crypto.BlsFpMul.X86_64.ADX.PublicPointers s t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [left.sp, right.sp, shared]
    · rw [left.arg2 dst rfl, right.arg2 dst rfl, shared]
    · rw [left.arg0 a rfl, right.arg0 a rfl, shared]
    · rw [left.arg1 b rfl, right.arg1 b rfl, shared]
  have mirrored := multiplier_public sameBase
    (multiply_invocation c dst a b left ctxL member apartA apartB writable useA useB leftReady).inputs
    (multiply_invocation d dst a b right ctxR member apartA apartB writable useA useB rightReady).inputs sharedEntry
  have traces := observedL.trans (mirrored.trans observedR.symm)
  exact ⟨_, _, _, size.le, proofL, traces.symm ▸ proofR⟩

end Accelerated

end Crypto.BlsG1Affine.X86_64
