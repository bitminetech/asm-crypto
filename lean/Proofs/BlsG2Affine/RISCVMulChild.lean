import Proofs.BlsG2Affine.RISCVShortBounds
import Proofs.BlsFp2Mul.RISCVEqual

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_read64 restricted_exec
  restricted_scope restrict_reads restrict_writes view_read_coefficients default_view_read_words
  view_register view_mem)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow)
open Crypto.BlsFp2Inverse.RISCV64 (range_read poolArea)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem mul_text {start s : CPU} (rip : s.pc = (anchor start riscvMultiplyDelta).pc)
    (j : BlsFp2Mul.RISCV64.Image) :
    BlsFp2Mul.RISCV64.extent s j = (Image.multiply j).region start := by
  unfold BlsFp2Mul.RISCV64.extent Image.region
  rw [multiply_at rip]
  rfl

private theorem mul_stack {start curr : CPU} (sp : curr.reg 2#5 = (layout start).workBase) :
    BlsFp2Mul.RISCV64.stack curr = childFrame start 384 := by
  change Region.mk (curr.reg 2#5 - 384#64) 384 = Region.mk ((layout start).workBase - 384#64) 384
  rw [sp]

private theorem mul_pool {origin s : CPU} (pc : s.pc = (anchor origin riscvMultiplyDelta).pc) :
    BlsFp2Mul.RISCV64.constants s = poolArea (inverseBase origin) := by
  change s.pc = origin.pc + BitVec.ofInt 64 riscvMultiplyDelta at pc
  unfold BlsFp2Mul.RISCV64.constants poolArea inverseBase anchor
    Crypto.BlsFpInverse.RISCV64.poolArea Crypto.BlsFp2Inverse.RISCV64.inverseAt
    Crypto.BlsFpInverse.RISCV64.powAt Crypto.BlsFpPow.RISCV64.poolArea Crypto.BlsFpPow.RISCV64.calleeBase
  rw [pc]
  apply congrArg (fun p => Region.mk p 56)
  simp only [BitVec.add_assoc]
  rfl

private theorem readable_image {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Addr}
    {s : CPU} (loaded : Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes base s.mem) :
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes base (view scope s).mem := by
  intro i h
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (base + BitVec.ofNat 64 i)) = _
  rw [restricted_read8]
  exact loaded i h

noncomputable def nested_multiply_inputs {base : Addr} (c : Invocation base) {s : CPU}
    (ctx : Context c s) (resultSlot : Operand) (a b : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨resultSlot, .multiply a b⟩ off)
    (even : off % 2 = 0) (writable : resultSlot.buffer ≠ .input) (sa : a.buffer ≠ .output) (sb : b.buffer ≠ .output)
    (aCan : reduced (read (layout c.cpu) s.mem a)) (bCan : reduced (read (layout c.cpu) s.mem b)) :
    BlsFp2Mul.RISCV64.Invocation (anchor c.cpu riscvMultiplyDelta).pc := by
  let sc := BlsFp2Mul.RISCV64.parameters s
  let cpu := view sc s
  have pc : s.pc = (anchor c.cpu riscvMultiplyDelta).pc := go.pc
  have ri : ∀ j, BlsFp2Mul.RISCV64.extent cpu j = (Image.multiply j).region c.cpu := mul_text pc
  have sameScope : BlsFp2Mul.RISCV64.parameters cpu = sc := rfl
  have ru : BlsFp2Mul.RISCV64.destination cpu = fp2Region ((resultSlot.address (layout c.cpu))) := by
    change fp2Region (s.reg 10#5) = _
    have dst : s.reg 10#5 = (resultSlot.address (layout c.cpu)) := go.argument0 resultSlot rfl
    rw [dst]
  have ra : BlsFp2Mul.RISCV64.left cpu = fp2Region ((a.address (layout c.cpu))) := by
    change fp2Region (s.reg 11#5) = _
    have src : s.reg 11#5 = (a.address (layout c.cpu)) := go.argument1 a rfl
    rw [src]
  have rb : BlsFp2Mul.RISCV64.right cpu = fp2Region ((b.address (layout c.cpu))) := by
    change fp2Region (s.reg 12#5) = _
    have src : s.reg 12#5 = (b.address (layout c.cpu)) := go.argument2 b rfl
    rw [src]
  have rs : BlsFp2Mul.RISCV64.stack cpu = childFrame c.cpu 384 := mul_stack go.pointers.work
  have rt : BlsFp2Mul.RISCV64.constants cpu = poolArea (inverseBase c.cpu) := mul_pool (s := s) pc
  have sValid := child_frame_valid c (n := 384) (by decide)
  have lValid := a.valid (valid_layout c)
  have rValid := b.valid (valid_layout c)
  have dValid := resultSlot.valid (valid_layout c)
  have link : (s.reg 1#5).toNat % 2 = 0 := by
    rw [go.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have evenBase := c.mapped.aligned .wrapper
    change c.cpu.pc.toNat % 2 = 0 at evenBase
    omega
  have aHeld {p : Addr}
      (h : (BlsFp2Mul.RISCV64.left cpu).Contains p ∨ (BlsFp2Mul.RISCV64.right cpu).Contains p) :
      sc.protected p := by
    rw [← sameScope]
    by_cases w : (BlsFp2Mul.RISCV64.destination cpu).Contains p
    · exact .inr (.inl w)
    · exact .inl (.inr (.inr ⟨h, w⟩))
  have addr (j : BlsFp2Mul.RISCV64.Image) : j.addr cpu = (Image.multiply j).address c.cpu :=
    congrArg Region.base (ri j)
  have childPlaced : BlsFp2Mul.RISCV64.Placed cpu cpu := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [addr]
      exact readable_image (ctx.mapped.code (.multiply j))
    · intro j
      rw [addr]
      exact (restricted_exec (scope := sc) (fun i hi => by
        rw [← sameScope]
        exact .inl (.inl ⟨j, ri j ▸ caller_region_contains_offset _ (show ((Image.multiply j).region c.cpu).Valid from (c.placement (.multiply j)).window.noWrap) _ hi⟩))).trans
          (ctx.mapped.exec (.multiply j))
    · intro j; rw [addr]; exact ctx.mapped.aligned (.multiply j)
  have poolRead : ReadWindow (poolArea (inverseBase c.cpu)) s.mem :=
    range_read c.pool.extent c.pool.aligned (fun p hit => ctx.canRead p (c.readConstants p (.inr (.inr hit))))
  have poolSame : ReadSame s.mem c.cpu.mem (poolArea (inverseBase c.cpu)) :=
    fun p hit => ctx.constant p (.inr (.inr hit))
  have stackHeld (p : Addr) (hit : (childFrame c.cpu 384).Contains p) := child_frame_inside c (by decide) p hit
  refine {
    cpu := cpu
    pc := pc
    placed := childPlaced
    grants := ?_
    authority := sameScope.symm ▸ restricted_scope sc s.mem
    codeValid := fun j => (ri j).symm ▸ (show ((Image.multiply j).region c.cpu).Valid from (c.placement (.multiply j)).window.noWrap)
    constantValid := rt.symm ▸ c.pool.extent
    leftValid := ra.symm ▸ lValid
    rightValid := rb.symm ▸ rValid
    resultValid := ru.symm ▸ dValid
    stackValid := rs.symm ▸ sValid
    stackSepCode := ?_
    stackSepPool := ?_
    stackSepLeft := by rw [rs, ra]; exact fun p h => a.outsideChild (valid_layout c) h.2 (stackHeld p h.1)
    stackSepRight := by rw [rs, rb]; exact fun p h => b.outsideChild (valid_layout c) h.2 (stackHeld p h.1)
    stackSepResult := by rw [rs, ru]; exact fun p h => resultSlot.outsideChild (valid_layout c) h.2 (stackHeld p h.1)
    resultSepCode := ?_
    resultSepPool := ?_
    leftAlias := by rw [ru, ra]; exact operand_alias (valid_layout c) resultSlot a
    rightAlias := by rw [ru, rb]; exact operand_alias (valid_layout c) resultSlot b
    leftCanonical := ?_
    rightCanonical := ?_
    alignedStack := ?_
    alignedReturn := link
    alignedResult := by rw [ru]; exact address_aligned c resultSlot
    alignedLeft := by rw [ra]; exact address_aligned c a
    alignedRight := by rw [rb]; exact address_aligned c b
    modulusValue := ?_
    negInverseValue := ?_
  }
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact restrict_reads (ra.symm ▸ lValid) (ra.symm ▸ read_operand c ctx a sa) (fun _ h => aHeld (.inl h))
    · exact restrict_reads (rb.symm ▸ rValid) (rb.symm ▸ read_operand c ctx b sb) (fun _ h => aHeld (.inr h))
    · apply restrict_reads (rt.symm ▸ c.pool.extent)
      · rw [rt]
        exact poolRead
      · intro p h; rw [← sameScope]; exact .inl (.inr (.inl h))
    · apply restrict_writes (ru.symm ▸ dValid) (ru.symm ▸ write_operand c ctx resultSlot writable)
      intro p h; rw [← sameScope]; exact .inl h
    · apply restrict_reads (rs.symm ▸ sValid) (rs.symm ▸ child_read c ctx (by decide : 384 ≤ 1248) (by decide))
      intro p h; rw [← sameScope]; exact .inr (.inr h)
    · apply restrict_writes (rs.symm ▸ sValid) (rs.symm ▸ child_write c ctx (by decide : 384 ≤ 1248) (by decide))
      intro p h; rw [← sameScope]; exact .inr h
  · intro j; rw [rs, ri]
    exact fun p h => c.separated p (.inr (child_inside c p (stackHeld p h.1))) (.inl ⟨.multiply j, h.2⟩)
  · rw [rs, rt]
    exact fun p h => c.separated p (.inr (child_inside c p (stackHeld p h.1))) (.inr (.inl (.inr (.inr h.2))))
  · intro j; rw [ru, ri]
    exact fun p h => c.separated p (output_exclusive c resultSlot writable p h.1) (.inl ⟨.multiply j, h.2⟩)
  · rw [ru, rt]
    exact fun p h => c.separated p (output_exclusive c resultSlot writable p h.1) (.inr (.inl (.inr (.inr h.2))))
  · rw [ra]
    change (readFp2 (restrictMem sc s.mem) ((a.address (layout c.cpu)))).canonical
    rw [view_read_coefficients]
    exact aCan
  · rw [rb]
    change (readFp2 (restrictMem sc s.mem) ((b.address (layout c.cpu)))).canonical
    rw [view_read_coefficients]
    exact bCan
  · change (s.reg 2#5).toNat % 16 = 0
    rw [go.pointers.work]
    change (c.cpu.reg 2 - 400#64).toNat % 16 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod,
      show (c.cpu.reg 2).toNat % 16 = 0 from c.stackAligned]
    decide
  · rw [rt]
    change BlsFpNeg.ARM64.readWords (restrictMem sc s.mem) (poolArea (inverseBase c.cpu)).base = _
    rw [default_view_read_words]
    exact (poolSame.limbs c.pool.extent (by change 48 ≤ 56; decide)).trans c.poolMatch
  · rw [rt, view_mem, restricted_read64]
    exact (poolSame.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.inverseMatch

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem multiply_execution {base : Addr} (c : Invocation base) {s : CPU}
    (ctx : Context c s) (resultSlot : Operand) (a b : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨resultSlot, .multiply a b⟩ off)
    (even : off % 2 = 0) (writable : resultSlot.buffer ≠ .input) (sa : a.buffer ≠ .output) (sb : b.buffer ≠ .output)
    (aCan : reduced (read (layout c.cpu) s.mem a)) (bCan : reduced (read (layout c.cpu) s.mem b)) :
    ∃ out, ChildResult c s out ⟨resultSlot, .multiply a b⟩
      (BlsFp2Mul.RISCV64.trace (view (BlsFp2Mul.RISCV64.parameters s) s)) := by
  let scope := BlsFp2Mul.RISCV64.parameters s
  let inner := nested_multiply_inputs c ctx resultSlot a b go even writable sa sb aCan bCan
  obtain ⟨native, result⟩ := BlsFp2Mul.RISCV64.full_execution inner
  obtain ⟨out, path, agrees, advanced, unchanged⟩ := restore_multiply c native go.pc s rfl ctx
  have regs (r : Reg) :
      (BlsFp2Mul.RISCV64.complete inner.cpu).reg r = out.reg r :=
    (congrArg (fun x : CPU => x.reg r) agrees).trans (view_register _ _ _)
  have returned : out.pc = s.reg 1#5 :=
    (congrArg CPU.pc agrees).symm.trans result.returns
  have outside (p : Addr) (avoidStack : ¬(layout c.cpu).child.Contains p)
      (avoidOutput : ¬(resultSlot.area (layout c.cpu)).Contains p) :
      out.mem.cells p = s.mem.cells p := by
    apply unchanged p
    intro h
    rcases h with outHit | stackHit
    · apply avoidOutput
      change (fp2Region (s.reg 10#5)).Contains p at outHit
      rw [go.argument0 resultSlot rfl] at outHit
      exact outHit
    · exact avoidStack (child_frame_inside c (by decide : 384 ≤ 1248) p (mul_stack go.pointers.work ▸ stackHit))
  refine ⟨out, ⟨path, advanced, ⟨?_, ?_⟩, outside, returned, (regs _).symm.trans result.stack, ?_⟩⟩
  · have numeric := result.value
    change (readFp2 (BlsFp2Mul.RISCV64.complete inner.cpu).mem (s.reg 10#5)).values =
      BlsFp2Mul.reference (readFp2 (restrictMem scope s.mem) (s.reg 11#5)).bytes
        (readFp2 (restrictMem scope s.mem) (s.reg 12#5)).bytes at numeric
    rw [congrArg CPU.mem agrees, view_mem, view_read_coefficients, view_read_coefficients, view_read_coefficients,
      go.argument0 resultSlot rfl, go.argument1 a rfl, go.argument2 b rfl, ← product_reference] at numeric
    simpa only [read, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
      BlsFp2Add.Coefficients.values, ofLE_words] using numeric
  · intro op distinct
    exact preserved_read (valid_layout c) distinct.symm outside
  · exact kept_of_saved ⟨(regs _).symm.trans result.platform.1, (regs _).symm.trans result.platform.2⟩
      (fun j => (regs _).symm.trans (result.saved j))

end Crypto.BlsG2Affine.RISCV64
