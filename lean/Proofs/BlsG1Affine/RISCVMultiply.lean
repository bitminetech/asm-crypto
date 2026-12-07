import Proofs.BlsG1Affine.RISCVInverseStage
import Proofs.BlsFp2Inverse.RISCVWindows
import Proofs.BlsFp2Mul.RISCVMontgomery
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs resultRegion leftRegion rightRegion constantRegion poolAddress
  Footprints Inputs CallGrants stableRegisters)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack savedMemory saveRegs save_outside read_outside_stack)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write even_offset)
open Crypto.BlsFp2Mul.RISCV64 (montgomeryCode)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.AES128CTR.RISCV64 (observations observations_length run_core run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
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
    constantRegion s = Crypto.BlsFpInverse.RISCV64.poolArea (inverseBase start) := by
  unfold constantRegion poolAddress
  rw [pc, multiply_location]
  rfl

private theorem alias_or_apart {l : Layout} (valid : l.Valid) (dst src : Operand) :
    (dst.area l).base = (src.area l).base ∨ (dst.area l).Disjoint (src.area l) := by
  by_cases same : dst = src
  · exact .inl (congrArg (fun a => (a.area l).base) same)
  · exact .inr (Operand.disjoint valid same)

private theorem multiply_regions {base : Addr} (c : Invocation base) {s : CPU} {off}
    (dst a b : Operand) (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off) :
    resultRegion s = dst.area (layout c.cpu) ∧ leftRegion s = a.area (layout c.cpu) ∧
      rightRegion s = b.area (layout c.cpu) ∧
      constantRegion s = Crypto.BlsFpInverse.RISCV64.poolArea (inverseBase c.cpu) := by
  refine ⟨?_, ?_, ?_, pool_location entry.pc⟩
  · exact congrArg (fun addr => Region.mk addr 48) (entry.argument0 dst rfl)
  · exact congrArg (fun addr => Region.mk addr 48) (entry.argument1 a rfl)
  · exact congrArg (fun addr => Region.mk addr 48) (entry.argument2 b rfl)

private theorem footprints {base : Addr} (c : Invocation base) {s : CPU} {off}
    (dst a b : Operand) (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off) : Footprints s := by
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
    exact alias_or_apart valid dst a
  · rw [dstShape, bShape]
    exact alias_or_apart valid dst b

private theorem nested_input {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (r : Footprints s) (poolShape : constantRegion s = Crypto.BlsFpInverse.RISCV64.poolArea (inverseBase c.cpu))
    (can : (readLimbs s.mem (s.reg 12)).value < Crypto.BlsFpNeg.modulus) : Inputs s := by
  have pool : ReadSame s.mem c.cpu.mem (Crypto.BlsFpInverse.RISCV64.poolArea (inverseBase c.cpu)) :=
    fun p held => ctx.constant p (.inr (.inr held))
  have poolWords := Crypto.BlsFpMul.RISCV64.load_limbs_outside s r.stack (constantRegion s)
    r.constants r.constantsSeparate (by change 48 ≤ 56; decide)
  have inv := read_outside_stack s r.stack (constantRegion s) r.constants r.constantsSeparate 48
    (by change 48 + 8 ≤ 56; decide)
  have rhs := Crypto.BlsFpMul.RISCV64.load_limbs_outside s r.stack (rightRegion s)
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
    (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output) :
    CallGrants s := by
  obtain ⟨dstShape, aShape, bShape, poolShape⟩ := multiply_regions c dst a b entry
  have right := footprints c dst a b entry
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

private theorem core_grants (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    Crypto.AES128CTR.RISCV64.DataGrants (ops.map .core) s ↔ Crypto.Poly1305.RISCV64.DataGrants ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons, Crypto.AES128CTR.RISCV64.DataGrants, Crypto.Poly1305.RISCV64.DataGrants,
      Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, ih]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
private theorem multiply_decoded : checkFragment Crypto.BlsFpMul.riscvInstructions 0 montgomeryCode = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem multiply_run {base : Addr} (c : Invocation base) {s : CPU} {off}
    (dst a b : Operand) (entry : Entered c.cpu s ⟨dst, .multiply a b⟩ off) (ctx : Context c s)
    (even : off % 2 = 0) (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output)
    (useB : b.buffer ≠ .output) (canonical : reduced (read (layout c.cpu) s.mem b)) :
    ∃ out, ChildResult c s out ⟨dst, .multiply a b⟩ (observations montgomeryCode s) := by
  have r := footprints c dst a b entry
  obtain ⟨dstShape, aShape, bShape, poolShape⟩ := multiply_regions c dst a b entry
  have right : (readLimbs s.mem (s.reg 12)).value < Crypto.BlsFpNeg.modulus := by
    change (readLimbs s.mem (rightRegion s).base).value < _
    rw [bShape]
    exact canonical
  have inputs := nested_input c ctx r poolShape right
  have data := (core_grants _ _).mpr (Crypto.BlsFpMul.RISCV64.call_grants s
    (nested_grants c dst a b entry ctx writable useA useB))
  have start : s.pc = Image.address c.cpu .multiply + BitVec.ofNat 64 0 := by simpa using entry.pc
  have replay := fragment_replay multiply_decoded start (ctx.mapped.code .multiply) (ctx.mapped.grants .multiply) data
  let out := Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.code s
  have actual : Replay (Image.multiply).bytes ((Image.multiply).address c.cpu) s (observations montgomeryCode s) out := by
    have execution : Crypto.P256.ModAdd.RISCV64.execute montgomeryCode s = out :=
      run_core Crypto.BlsFpMul.RISCV64.code s
    exact execution ▸ replay
  obtain ⟨answer, result⟩ := Crypto.BlsFpMul.RISCV64.serial_effect s inputs
  have memory : out.mem =
      Crypto.BlsFpNeg.ARM64.writeWords (savedMemory s) (dst.address (layout c.cpu)) answer := by
    have arg : s.reg 10 = dst.address (layout c.cpu) := entry.argument0 dst rfl
    change (Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.code s).mem = _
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
  refine ⟨out, .segment ctx (.inr rfl) actual, ctx.advance actual, ⟨?_, ?_⟩, outside,
    result.pc.trans (align_link _ link), result.stack, ?_⟩
  · have aWords := Crypto.BlsFpMul.RISCV64.load_limbs_outside s r.stack (leftRegion s)
      r.left r.leftSeparate (by change 48 ≤ 48; decide)
    have bWords := Crypto.BlsFpMul.RISCV64.load_limbs_outside s r.stack (rightRegion s)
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
    · have test : ∀ x ∈ stableRegisters, montgomeryCode.all (fun op => decide (op.registerTarget ≠ some x)) = true := by
        decide +kernel
      have keep := run_keeps_register montgomeryCode s reg (fun op present =>
        of_decide_eq_true (List.all_eq_true.mp (test reg stable) op present))
      rw [montgomeryCode, run_core] at keep
      exact keep
    · have projection : saveRegs.zipIdx.map Prod.fst = saveRegs := by decide +kernel
      rw [← projection] at spilled
      obtain ⟨slot, ht, rfl⟩ := List.mem_map.mp spilled
      exact Crypto.BlsFpMul.RISCV64.restore_saved s out answer r result slot ht

private theorem observation_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons, observations, Crypto.Poly1305.RISCV64.observations]
    rw [ih]
    rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4500000 in
theorem multiply_pair {base : Addr} (c d : Invocation base) {s t : CPU}
    (dst a b : Operand) {off : Nat} (l : Entered c.cpu s ⟨dst, .multiply a b⟩ off)
    (r : Entered d.cpu t ⟨dst, .multiply a b⟩ off) (ctxL : Context c s) (ctxR : Context d t)
    (even : off % 2 = 0) (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (leftCan : reduced (read (layout c.cpu) s.mem b)) (rightCan : reduced (read (layout d.cpu) t.mem b))
    (equal : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ Crypto.BlsFpMul.RISCV64.code.length ∧
      ChildResult c s outL ⟨dst, .multiply a b⟩ events ∧ ChildResult d t outR ⟨dst, .multiply a b⟩ events := by
  have origin := c.pc.trans d.pc.symm
  have pub : Crypto.Poly1305.RISCV64.PublicFlow Crypto.BlsFpMul.RISCV64.initialRegisters s t := by
    constructor
    · rw [l.pc, r.pc, anchor, anchor, origin]
    · intro x member
      simp only [Crypto.BlsFpMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · change s.reg 1#5 = t.reg 1#5
        rw [l.link, r.link, origin]
      · change s.reg 2#5 = t.reg 2#5
        rw [l.pointers.work, r.pointers.work, equal]
      · change s.reg 10#5 = t.reg 10#5
        rw [l.argument0 dst rfl, r.argument0 dst rfl, equal]
      · change s.reg 11#5 = t.reg 11#5
        rw [l.argument1 a rfl, r.argument1 a rfl, equal]
      · change s.reg 12#5 = t.reg 12#5
        rw [l.argument2 b rfl, r.argument2 b rfl, equal]
  have trace : observations montgomeryCode s = observations montgomeryCode t := by
    unfold montgomeryCode
    rw [observation_core, observation_core]
    exact Crypto.BlsFpMul.RISCV64.public_trace pub
  obtain ⟨x, first⟩ := multiply_run c dst a b l ctxL even writable useA useB leftCan
  obtain ⟨y, second⟩ := multiply_run d dst a b r ctxR even writable useA useB rightCan
  refine ⟨x, y, _, ?_, first, trace.symm ▸ second⟩
  rw [observations_length, montgomeryCode, List.length_map]

end Crypto.BlsG1Affine.RISCV64
