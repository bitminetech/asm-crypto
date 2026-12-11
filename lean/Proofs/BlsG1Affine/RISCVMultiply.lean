import Proofs.BlsG1Affine.RISCVInverseStage
import Proofs.BlsFp2Inverse.RISCVWindows
import Proofs.BlsFpMul.RISCVStandardAmbient
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack savedMemory saveRegs save_outside read_outside_stack)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write even_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.Poly1305.RISCV64 (Replay execute observations fragment_replay)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (align_link)

private theorem child_stack_slice {start s : CPU} {site : Site} {off}
    (entry : Entered start s site off) :
    stackRegion s = regionSlice (frame start) 1040 80 := by
  change (⟨s.reg 2#5 - 80#64, 80⟩ : Region) = ⟨start.reg 2 - 1376#64 + 1040#64, 80⟩
  rw [entry.pointers.work]
  have address (p : Addr) : p - 256#64 - 80#64 = p - 1376#64 + 1040#64 := by bv_omega
  rw [show (layout start).workBase = start.reg 2 - 256#64 from rfl, address]

private theorem nested_inside {base : Addr} (c : Invocation base) {s : CPU} {site : Site} {off}
    (entry : Entered c.cpu s site off) (p : Addr) (held : (stackRegion s).Contains p) :
    (layout c.cpu).child.Contains p := by
  rw [child_stack_slice entry] at held
  have first : (layout c.cpu).child = regionSlice (frame c.cpu) 0 1120 := by
    change _ = (⟨(frame c.cpu).base + 0#64, 1120⟩ : Region)
    rw [BitVec.add_zero]
    rfl
  rw [first]
  have same : regionSlice (frame c.cpu) 1040 80 =
      regionSlice (regionSlice (frame c.cpu) 0 1120) 1040 80 := by simp [regionSlice]
  rw [same] at held
  exact regionSlice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1120 ≤ 1376; decide))
    (by decide : 1040 + 80 ≤ 1120) p held

private theorem pool_location {start s : CPU} (pc : s.pc = multiplyBase start) :
    constantRegion s = Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase start) := by
  unfold constantRegion poolAddress
  rw [pc, multiply_location]
  rfl

private theorem multiply_regions {base : Addr} (c : Invocation base) {s : CPU} {off}
    (dst a b : Operand) (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off) :
    resultRegion s = dst.area (layout c.cpu) ∧ leftRegion s = a.area (layout c.cpu) ∧
      rightRegion s = b.area (layout c.cpu) ∧
      constantRegion s = Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase c.cpu) := by
  refine ⟨?_, ?_, ?_, pool_location entry.pc⟩
  · exact congrArg (fun addr => Region.mk addr 48) (entry.argument2 dst rfl)
  · exact congrArg (fun addr => Region.mk addr 48) (entry.argument0 a rfl)
  · exact congrArg (fun addr => Region.mk addr 48) (entry.argument1 b rfl)

private theorem footprints {base : Addr} (c : Invocation base) {s : CPU} {off}
    (dst a b : Operand) (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off)
    (apartA : dst ≠ a) (apartB : dst ≠ b) : Footprints s := by
  obtain ⟨dstShape, aShape, bShape, poolShape⟩ := multiply_regions c dst a b entry
  have valid := valid_layout c
  refine ⟨?_, dstShape.symm ▸ dst.valid valid, aShape.symm ▸ a.valid valid, bShape.symm ▸ b.valid valid,
    poolShape.symm ▸ c.pool.extent, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [child_stack_slice entry]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1040 + 80 ≤ 1376; decide)
  · exact fun p h => dst.outsideChild valid (dstShape ▸ h.2) (nested_inside c entry p h.1)
  · exact fun p h => a.outsideChild valid (aShape ▸ h.2) (nested_inside c entry p h.1)
  · exact fun p h => b.outsideChild valid (bShape ▸ h.2) (nested_inside c entry p h.1)
  · exact fun p h => c.separated p (.inr (child_inside c p (nested_inside c entry p h.1)))
      (.inr (.inl (.inr (.inr (poolShape ▸ h.2)))))
  · rw [dstShape, aShape]
    exact Operand.disjoint valid apartA
  · rw [dstShape, bShape]
    exact Operand.disjoint valid apartB

private theorem nested_input {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (r : Footprints s) (poolShape : constantRegion s = Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase c.cpu))
    (can : (readLimbs s.mem (s.reg 11)).value < Crypto.BlsFpNeg.modulus) : Inputs s := by
  have pool : ReadSame s.mem c.cpu.mem (Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase c.cpu)) :=
    fun p held => ctx.constant p (.inr (.inr held))
  have poolWords := load_limbs_outside s r.stack (constantRegion s)
    r.constants r.constantsSeparate (by change 48 ≤ 56; decide)
  have inv := read_outside_stack s r.stack (constantRegion s) r.constants r.constantsSeparate 48
    (by change 48 + 8 ≤ 56; decide)
  have rhs := load_limbs_outside s r.stack (rightRegion s)
    r.right r.rightSeparate (by change 48 ≤ 48; decide)
  have table : (constantRegion s).base = poolAddress s := rfl
  refine ⟨poolWords.trans ?_, inv.trans ?_, ?_⟩
  · rw [poolShape]
    exact (pool.limbs c.pool.extent (by change 48 ≤ 56; decide)).trans c.poolMatch
  · rw [poolShape]
    exact (pool.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.inverseMatch
  · change (readLimbs (savedMemory s) (rightRegion s).base).value < _
    rw [rhs]
    exact can

private theorem read_operand {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (a : Operand) (source : a.buffer ≠ .output) :
    Crypto.BlsFp2Square.RISCV64.ReadWindow (a.area (layout c.cpu)) s.mem := by
  refine range_read (a.valid (valid_layout c)) (address_aligned c a) ?_
  intro p held
  have inside := a.inside (valid_layout c) held
  apply ctx.canRead
  cases which : a.buffer
  · apply c.readInput p
    change ((layout c.cpu).region .input).Contains p
    rwa [which] at inside
  · exact c.readStack p (work_inside c p (which ▸ inside))
  · exact (source which).elim

set_option maxRecDepth 15000 in
private theorem nested_grants {base : Addr} (c : Invocation base) {s : CPU} {off}
    (dst a b : Operand) (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off) (ctx : Context c s)
    (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (apartA : dst ≠ a) (apartB : dst ≠ b) :
    CallGrants s := by
  obtain ⟨dstShape, aShape, bShape, poolShape⟩ := multiply_regions c dst a b entry
  have right := footprints c dst a b entry apartA apartB
  have oldSpace := c.stackAvailable
  change 1376 ≤ (c.cpu.reg 2).toNat at oldSpace
  have finish := frame_base_end (c.cpu.reg 2) 256 (by omega)
  have stackAligned := c.stackAligned
  have work : (s.reg 2#5).toNat % 16 = 0 := by
    rw [entry.pointers.work]
    change (c.cpu.reg 2 - 256#64).toNat % 16 = 0
    omega
  have saved : (stackRegion s).base.toNat % 8 = 0 := by
    change (s.reg 2#5 - 80#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change ((2^64 - 80 + (s.reg 2#5).toNat) % 2^64) % 8 = 0
    omega
  have readSlot (p : Addr) (held : (stackRegion s).Contains p) :=
    ctx.canRead p (c.readStack p (child_inside c p (nested_inside c entry p held)))
  have writeSlot (p : Addr) (held : (stackRegion s).Contains p) :=
    ctx.canWrite p (c.writeStack p (child_inside c p (nested_inside c entry p held)))
  have rg := range_read right.stack saved readSlot
  have wg := range_write right.stack saved writeSlot
  have output := range_write (dst.valid (valid_layout c)) (address_aligned c dst)
    (fun p held => ctx.canWrite p ((output_exclusive c dst writable p held).elim (c.writeOutput p) (c.writeStack p)))
  have table := range_read c.pool.extent c.pool.aligned
    (fun p held => ctx.canRead p (c.readConstants p (.inr (.inr held))))
  have regA := congrArg Region.base aShape
  have regB := congrArg Region.base bShape
  have regDst := congrArg Region.base dstShape
  have poolBase := congrArg Region.base poolShape
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n aligned fits
    change (Access.read ((leftRegion s).base + BitVec.ofNat 64 n) .double).permitted s.mem = true
    rw [regA]
    exact read_operand c ctx a useA n aligned fits
  · intro n aligned fits
    change (Access.read ((rightRegion s).base + BitVec.ofNat 64 n) .double).permitted s.mem = true
    rw [regB]
    exact read_operand c ctx b useB n aligned fits
  · intro n aligned fits
    change (Access.read ((constantRegion s).base + BitVec.ofNat 64 n) .double).permitted s.mem = true
    rw [poolBase]
    exact table n aligned fits
  · intro n aligned fits
    change (Access.write ((resultRegion s).base + BitVec.ofNat 64 n) .double).permitted s.mem = true
    rw [regDst]
    exact output n aligned fits
  · exact fun n aligned fits => rg n aligned (by change n + 8 ≤ 80; omega)
  · exact fun n aligned fits => wg n aligned (by change n + 8 ≤ 80; omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem multiply_run {base : Addr} (c : Invocation base) {s : CPU} {off}
    (dst a b : Operand) (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off) (ctx : Context c s)
    (even : off % 2 = 0) (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output)
    (useB : b.buffer ≠ .output) (apartA : dst ≠ a) (apartB : dst ≠ b) (canonical : reduced (read (layout c.cpu) s.mem b)) :
    ∃ out, ChildResult c s out ⟨dst, .multiply a b⟩ (observations stagedCode s) := by
  have r := footprints c dst a b entry apartA apartB
  obtain ⟨dstShape, aShape, bShape, poolShape⟩ := multiply_regions c dst a b entry
  have right : (readLimbs s.mem (s.reg 11)).value < Crypto.BlsFpNeg.modulus := by
    change (readLimbs s.mem (rightRegion s).base).value < _
    rw [bShape]
    exact canonical
  have inputs := nested_input c ctx r poolShape right
  have data := call_grants s (nested_grants c dst a b entry ctx writable useA useB apartA apartB)
  have start : s.pc = Image.address c.cpu .multiply + BitVec.ofNat 64 0 := by simpa using entry.pc
  obtain ⟨events, replay⟩ := fragment_replay image_checked start (ctx.mapped.code .multiply) (ctx.mapped.grants .multiply) data
  let out := execute stagedCode s
  have actual : Replay Crypto.BlsFpMul.Standard.riscvInstructions s.pc s stagedCode (observations stagedCode s) out :=
    replay.observations_eq ▸ (entry.pc.symm ▸ replay)
  obtain ⟨answer, result⟩ := serial_effect s inputs
  have memory : out.mem =
      Crypto.BlsFpNeg.ARM64.writeWords (savedMemory s) (dst.address (layout c.cpu)) answer := by
    have arg : s.reg 12 = dst.address (layout c.cpu) := entry.argument2 dst rfl
    change (execute stagedCode s).mem = _
    rw [result.memory, arg]
    rfl
  have write : Crypto.BlsFp2Mul.FieldWrite (savedMemory s) out.mem (dst.address (layout c.cpu)) answer := by
    rw [memory]
    exact Crypto.BlsFp2Mul.FieldWrite.of_store _ _ _ (dst.valid (valid_layout c))
  have outside (p : Addr) (child : ¬(layout c.cpu).child.Contains p)
      (outDst : ¬(dst.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p :=
    (write.outside p outDst).trans (save_outside s r.stack p (fun before => child (nested_inside c entry p before)))
  have link : (s.reg 1#5).toNat % 2 = 0 := by
    rw [entry.link]
    exact even_offset _ _ (ctx.mapped.aligned .wrapper) (by omega)
  have unaltered (p : Addr) (offBorrow : ¬(Crypto.BlsG1Affine.RISCV64.scope c.cpu).exclusive p) :
      out.mem.cells p = s.mem.cells p :=
    outside p (fun h => offBorrow (.inr (child_inside c p h)))
      (fun h => offBorrow (output_exclusive c dst writable p h))
  refine ⟨out, .multiply ctx entry.pc actual, ctx.after_field (replay_perm actual) (replay_read actual) unaltered, ⟨?_, ?_⟩, outside,
    result.pc.trans (align_link _ link), result.stack, ?_⟩
  · have aWords := load_limbs_outside s r.stack (leftRegion s)
      r.left r.leftSeparate (by change 48 ≤ 48; decide)
    have bWords := load_limbs_outside s r.stack (rightRegion s)
      r.right r.rightSeparate (by change 48 ≤ 48; decide)
    have relation := result.refer
    change answer.value = Crypto.BlsFpMul.referenceValue (readLimbs (savedMemory s) (leftRegion s).base).value
      (readLimbs (savedMemory s) (rightRegion s).base).value at relation
    rw [aWords, bWords, aShape, bShape] at relation
    unfold read
    rw [show readLimbs out.mem (dst.address (layout c.cpu)) =
      Crypto.BlsFpNeg.ARM64.readWords out.mem (dst.address (layout c.cpu)) from rfl, write.result]
    exact relation
  · exact fun op apart => preserved_read (valid_layout c) apart.symm outside
  · intro reg member
    have classify : ∀ x ∈ AbiRegs, x ∈ stableRegisters ∨ x ∈ saveRegs := by decide +kernel
    rcases classify reg member with stable | spilled
    · have test : ∀ x ∈ stableRegisters, stagedCode.all (fun op => decide (op.target ≠ some x)) = true := by
        decide +kernel
      exact actual.keeps_register reg (fun op present =>
        of_decide_eq_true (List.all_eq_true.mp (test reg stable) op present))
    · have projection : saveRegs.zipIdx.map Prod.fst = saveRegs := by decide +kernel
      rw [← projection] at spilled
      obtain ⟨slot, ht, rfl⟩ := List.mem_map.mp spilled
      exact restore_saved s out answer r result slot ht

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4500000 in
theorem multiply_pair {base : Addr} (c d : Invocation base) {s t : CPU}
    (dst a b : Operand) {off : Nat} (l : Entered c.cpu s ⟨dst, .multiply a b⟩ off)
    (r : Entered d.cpu t ⟨dst, .multiply a b⟩ off) (ctxL : Context c s) (ctxR : Context d t)
    (even : off % 2 = 0) (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (apartA : dst ≠ a) (apartB : dst ≠ b)
    (leftCan : reduced (read (layout c.cpu) s.mem b)) (rightCan : reduced (read (layout d.cpu) t.mem b))
    (equal : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ stagedCode.length ∧
      ChildResult c s outL ⟨dst, .multiply a b⟩ events ∧ ChildResult d t outR ⟨dst, .multiply a b⟩ events := by
  have origin := c.pc.trans d.pc.symm
  have pub : Crypto.Poly1305.RISCV64.PublicFlow initialRegisters s t := by
    constructor
    · rw [l.pc, r.pc, anchor, anchor, origin]
    · intro x member
      simp only [initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · change s.reg 1#5 = t.reg 1#5
        rw [l.link, r.link, origin]
      · change s.reg 2#5 = t.reg 2#5
        rw [l.pointers.work, r.pointers.work, equal]
      · change s.reg 10#5 = t.reg 10#5
        rw [l.argument0 a rfl, r.argument0 a rfl, equal]
      · change s.reg 11#5 = t.reg 11#5
        rw [l.argument1 b rfl, r.argument1 b rfl, equal]
      · change s.reg 12#5 = t.reg 12#5
        rw [l.argument2 dst rfl, r.argument2 dst rfl, equal]
  have trace := public_trace pub
  obtain ⟨x, first⟩ := multiply_run c dst a b l ctxL even writable useA useB apartA apartB leftCan
  obtain ⟨y, second⟩ := multiply_run d dst a b r ctxR even writable useA useB apartA apartB rightCan
  refine ⟨x, y, _, ?_, first, trace.symm ▸ second⟩
  have length (ops : List Crypto.Poly1305.RISCV64.Op) (start : CPU) :
      (observations ops start).length = ops.length := by
    induction ops generalizing start with
    | nil => rfl
    | cons op tail ih => exact congrArg (· + 1) (ih (op.step start))
  exact (length _ _).le

end Crypto.BlsG1Affine.RISCV64
