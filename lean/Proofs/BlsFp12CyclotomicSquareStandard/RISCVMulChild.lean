import Proofs.BlsFp12CyclotomicSquareStandard.RISCVChildBounds
import Proofs.BlsFp2MulStandard.RISCVClipped
import Proofs.BlsFp12CyclotomicSquareStandard.RISCVChildResult

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_read_coefficients view_register view_mem)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

namespace Mul
export Crypto.BlsFp2MulStandard.RISCV64 (Resources Invocation Image parameters extent)
end Mul

private theorem multiply_pool {start child : CPU} (pc : child.pc = (anchor start riscvMulDelta).pc)
    (o : Crypto.BlsFp2MulStandard.Operation) : Crypto.BlsFp2MulStandard.RISCV64.constants child o = arithmeticPool start (id o) := by
  cases o <;> simp only [Crypto.BlsFp2MulStandard.RISCV64.constants, arithmeticPool, pc, anchor, id,
    Crypto.BlsFp2MulStandard.RISCV64.constants, BitVec.add_assoc] <;> rfl

theorem multiply_stack {origin child : CPU} {i : Fin 11} {src b : Operand} {off : Nat}
    (entry : Entered origin child ⟨i, .multiply src b⟩ off) :
    Crypto.BlsFp2MulStandard.RISCV64.stack child = childFrame origin 304 := by
  change Region.mk (child.reg 2#5 - 304#64) 304 = Region.mk ((layout origin).workBase - 304#64) 304
  rw [entry.pointers.work]

noncomputable def multiply_invocation {base : Addr} (c : Invocation base) {child : CPU} {off : Nat}
    (i : Fin 11) (src b : Operand) (entry : Entered c.cpu child ⟨i, .multiply src b⟩ off)
    (ctx : Context c child) (even : off % 2 = 0) (source : Operand.work i ≠ src) (second : Operand.work i ≠ b)
    (ready : reduced (read (layout c.cpu) child.mem src)) (readyB : reduced (read (layout c.cpu) child.mem b)) :
    Mul.Invocation (Image.address c.cpu (.multiply .wrapper)) := by
  apply Crypto.BlsFp2MulStandard.RISCV64.clipped
  let dst := Operand.work i
  have pc : child.pc = (anchor c.cpu riscvMulDelta).pc := entry.pc
  have img (j : Mul.Image) : j.addr child = (Image.multiply j).address c.cpu := by
    cases j <;> simp only [Image.address, Crypto.BlsFp2MulStandard.RISCV64.Image.addr, pc]
  have si : Crypto.BlsFp2MulStandard.RISCV64.leftInput child = src.region (layout c.cpu) := by
    change (⟨child.reg 10#5, 96⟩ : Region) = _
    rw [entry.argument0 src rfl]
    rfl
  have sd : Crypto.BlsFp2MulStandard.RISCV64.destination child = dst.region (layout c.cpu) := by
    change (⟨child.reg 12#5, 96⟩ : Region) = _
    rw [entry.argument2 dst rfl]
    rfl
  have sb : Crypto.BlsFp2MulStandard.RISCV64.rightInput child = b.region (layout c.cpu) := by
    change (⟨child.reg 11#5, 96⟩ : Region) = _
    rw [entry.argument1 b rfl]
    rfl
  have st := multiply_stack entry
  have pool := multiply_pool pc
  have valid := valid_layout c
  have stackHeld (p : Addr) (yes : (Crypto.BlsFp2MulStandard.RISCV64.stack child).Contains p) : (scope c.cpu).exclusive p :=
    .inr (child_inside c p (child_frame_inside c (by decide) p (st ▸ yes)))
  have dstHeld (p : Addr) (yes : (Crypto.BlsFp2MulStandard.RISCV64.destination child).Contains p) : (scope c.cpu).exclusive p :=
    output_exclusive c i p (sd ▸ yes)
  have code (j : Mul.Image) : Mul.extent child j = (Image.multiply j).region c.cpu := by
    unfold Mul.extent Image.region Image.bytes
    rw [img]
  have poolHeld (o : Crypto.BlsFp2MulStandard.Operation) (p : Addr) (h : (Crypto.BlsFp2MulStandard.RISCV64.constants child o).Contains p) :
      (scope c.cpu).shared p := .inr (.inl ⟨_, pool o ▸ h⟩)
  refine {
    cpu := child
    pc := pc
    placed := ⟨fun j => img j ▸ ctx.mapped.code (.multiply j),
      fun j => img j ▸ ctx.mapped.exec (.multiply j),
      fun j => img j ▸ ctx.mapped.aligned (.multiply j)⟩
    grants := {
      left := si.symm ▸ read_operand c ctx src
      right := sb.symm ▸ read_operand c ctx b
      table := fun o => (pool o).symm ▸ arithmetic_read c ctx (id o)
      result := sd.symm ▸ write_operand c ctx i
      stackRead := st.symm ▸ child_read c ctx (by decide) (by decide)
      stackWrite := st.symm ▸ child_write c ctx (by decide) (by decide) }
    codeValid := fun j => (code j).symm ▸ (c.placement (.multiply j)).window.noWrap
    constantValid := fun o => (pool o).symm ▸ (c.arithmetic (id o)).extent
    resultValid := sd.symm ▸ dst.valid valid
    stackValid := st.symm ▸ child_frame_valid c (by decide)
    stackSepCode := fun j p h => c.separated p (stackHeld p h.1) (.inl ⟨.multiply j, code j ▸ h.2⟩)
    stackSepPool := fun o p h => c.separated p (stackHeld p h.1) (poolHeld o p h.2)
    stackSepResult := fun p h => dst.outsideChild valid (sd ▸ h.2) (child_frame_inside c (by decide) p (st ▸ h.1))
    resultSepCode := fun j p h => c.separated p (dstHeld p h.1) (.inl ⟨.multiply j, code j ▸ h.2⟩)
    resultSepPool := fun o p h => c.separated p (dstHeld p h.1) (poolHeld o p h.2)
    leftValid := si.symm ▸ src.valid valid
    stackSepLeft := fun p h => src.outsideChild valid (si ▸ h.2) (child_frame_inside c (by decide) p (st ▸ h.1))
    outputLeft := by rw [sd, si]; exact Operand.disjoint valid source
    leftCanonical := by rw [si]; exact ready
    alignedLeft := si.symm ▸ address_aligned c src
    rightValid := sb.symm ▸ b.valid valid
    stackSepRight := fun p h => b.outsideChild valid (sb ▸ h.2) (child_frame_inside c (by decide) p (st ▸ h.1))
    outputRight := by rw [sd, sb]; exact Operand.disjoint valid second
    rightCanonical := by rw [sb]; exact readyB
    alignedRight := sb.symm ▸ address_aligned c b
    alignedResult := sd.symm ▸ address_aligned c dst
    modulusValue := fun o => (congrArg Region.base (pool o)).symm ▸ arithmetic_match c ctx (id o)
    negInverseValue := (congrArg Region.base (pool .multiply)).symm ▸ arithmetic_inverse c ctx
    alignedStack := ?_
    alignedReturn := ?_ }
  · change (child.reg 2#5).toNat % 16 = 0
    rw [entry.pointers.work]
    have aligned := c.stackAligned
    have room := c.stackAvailable
    change 1840 ≤ _ at room
    have endpoint := Crypto.HMACSHA256.frame_base_end (c.cpu.reg 2) 592 (by omega)
    change (c.cpu.reg 2 - 592#64).toNat % 16 = 0
    omega
  · change (child.reg 1#5).toNat % 2 = 0
    rw [entry.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have codeEven := c.mapped.aligned .wrapper
    change c.cpu.pc.toNat % 2 = 0 at codeEven
    omega
theorem multiply_run {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (i : Fin 11) (src b : Operand) (entry : Entered c.cpu s ⟨i, .multiply src b⟩ off)
    (ctx : Context c s) (even : off % 2 = 0) (source : Operand.work i ≠ src) (second : Operand.work i ≠ b)
    (ready : reduced (read (layout c.cpu) s.mem src)) (readyB : reduced (read (layout c.cpu) s.mem b)) :
    let cpu := view (Mul.parameters s) s
    ∃ out, ChildResult c s out ⟨i, .multiply src b⟩ (Crypto.BlsFp2MulStandard.RISCV64.trace cpu) := by
  let call := multiply_invocation c i src b entry ctx even source second ready readyB
  let cpu := view (Mul.parameters s) s
  have located : s.pc = (anchor c.cpu riscvMulDelta).pc := entry.pc
  obtain ⟨path, result⟩ := Crypto.BlsFp2MulStandard.RISCV64.full_execution call
  obtain ⟨out, replay, viewOut, ctxOut, frame⟩ := restore_multiply c path located s rfl ctx
  have x0 := entry.argument2 (.work i) rfl
  have x1 := entry.argument0 src rfl
  have untouched (p : Addr) (outside : ¬(layout c.cpu).child.Contains p)
      (except : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      out.mem.cells p = s.mem.cells p := by
    apply frame
    intro written
    rcases written with dst | child
    · change (⟨s.reg 12#5, 96⟩ : Region).Contains p at dst
      rw [x0] at dst
      exact except dst
    · rw [multiply_stack entry] at child
      exact outside (child_frame_inside c (by decide) p child)
  have kept (r : Reg) : out.reg r = (Crypto.BlsFp2MulStandard.RISCV64.complete cpu).reg r :=
    (view_register _ _ _).symm.trans (congrArg (fun q : CPU => q.reg r) viewOut.symm)
  refine ⟨out, ⟨replay, ctxOut, ⟨?_, ?_⟩, untouched,
    (congrArg CPU.pc viewOut).symm.trans result.returns,
    (kept _).trans result.stack, ?_⟩⟩
  · have eq := result.value
    change (Crypto.BlsFp6Neg.readFp2 (Crypto.BlsFp2MulStandard.RISCV64.complete cpu).mem (s.reg 12#5)).values =
      Crypto.BlsFp2MulStandard.ethlibReference (Crypto.BlsFp6Neg.readFp2 (restrictMem (Mul.parameters s) s.mem) (s.reg 10#5)).bytes
        (Crypto.BlsFp6Neg.readFp2 (restrictMem (Mul.parameters s) s.mem) (s.reg 11#5)).bytes at eq
    have mem : (Crypto.BlsFp2MulStandard.RISCV64.complete cpu).mem =
        (view (Mul.parameters s) out).mem := congrArg CPU.mem viewOut
    rw [mem, view_mem, view_read_coefficients, view_read_coefficients, view_read_coefficients, x0, x1, entry.argument1 b rfl, Crypto.BlsFp2MulStandard.ethlib_agreement _ _ (by rw [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]; exact ready.1) (by rw [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]; exact ready.2)
        (by rw [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]; exact readyB.1) (by rw [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]; exact readyB.2), ← product_reference] at eq
    simp only [Crypto.BlsFp6MulV.representative, Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at eq
    exact eq
  · intro a different
    exact preserved_read (valid_layout c) different.symm untouched
  · exact kept_of_saved ⟨(kept _).trans result.platform.1, (kept _).trans result.platform.2⟩
      (fun j => (kept _).trans (result.saved j))

private theorem multiply_trace_across {a b : Addr} (one : a = b)
    (s : Mul.Invocation a) (t : Mul.Invocation b)
    (same : Crypto.BlsFp2MulStandard.RISCV64.SamePublic s.cpu t.cpu) :
    Crypto.BlsFp2MulStandard.RISCV64.trace s.cpu = Crypto.BlsFp2MulStandard.RISCV64.trace t.cpu := by
  cases one
  exact Crypto.BlsFp2MulStandard.RISCV64.public_trace s t same

theorem multiply_pair {base : Addr} (c d : Invocation base) {s t : CPU} {off : Nat}
    (i : Fin 11) (src b : Operand) (left : Entered c.cpu s ⟨i, .multiply src b⟩ off)
    (right : Entered d.cpu t ⟨i, .multiply src b⟩ off) (sc : Context c s) (tc : Context d t)
    (even : off % 2 = 0) (source : Operand.work i ≠ src) (second : Operand.work i ≠ b)
    (ls : reduced (read (layout c.cpu) s.mem src)) (lsB : reduced (read (layout c.cpu) s.mem b)) (rs : reduced (read (layout d.cpu) t.mem src)) (rsB : reduced (read (layout d.cpu) t.mem b))
    (pc : c.cpu.pc = d.cpu.pc) (layoutEq : layout c.cpu = layout d.cpu) :
    let trace := Crypto.BlsFp2MulStandard.RISCV64.trace (view (Mul.parameters s) s)
    ∃ outL outR, ChildResult c s outL ⟨i, .multiply src b⟩ trace ∧
      ChildResult d t outR ⟨i, .multiply src b⟩ trace := by
  let a := multiply_invocation c i src b left sc even source second ls lsB
  let rightCall := multiply_invocation d i src b right tc even source second rs rsB
  have shared : Crypto.BlsFp2MulStandard.RISCV64.SamePublic a.cpu rightCall.cpu := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.pc = t.pc
      rw [left.pc, right.pc]
      exact congrArg (fun p => p + BitVec.ofInt 64 riscvMulDelta) pc
    · change s.reg 2#5 = t.reg 2#5
      rw [left.pointers.work, right.pointers.work, layoutEq]
    · change s.reg 12#5 = t.reg 12#5
      rw [left.argument2 (.work i) rfl, right.argument2 (.work i) rfl, layoutEq]
    · change s.reg 10#5 = t.reg 10#5
      rw [left.argument0 src rfl, right.argument0 src rfl, layoutEq]
    · change s.reg 11#5 = t.reg 11#5
      rw [left.argument1 b rfl, right.argument1 b rfl, layoutEq]
    · change s.reg 1#5 = t.reg 1#5
      rw [left.link, right.link, pc]
  have one : (Image.multiply .wrapper).address c.cpu = (Image.multiply .wrapper).address d.cpu :=
    congrArg (fun p => p + BitVec.ofInt 64 riscvMulDelta) pc
  have trace := multiply_trace_across one a rightCall shared
  obtain ⟨outL, stepL⟩ := multiply_run c i src b left sc even source second ls lsB
  obtain ⟨outR, stepR⟩ := multiply_run d i src b right tc even source second rs rsB
  exact ⟨outL, outR, stepL, trace.symm ▸ stepR⟩

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64
