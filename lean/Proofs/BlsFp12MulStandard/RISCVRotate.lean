import Proofs.BlsFp12MulStandard.RISCVMultiply
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp6MulVStandard.RISCVEqual

namespace Crypto.BlsFp12MulStandard.RISCV64.Rotate

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.BlsFp12Mul.RISCV64 (platformByte)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6MulVStandard.RISCV64
  (input output nestedCode Inputs Boundary child child_pc entered_effect start_path call_path Placed Run observation complete rotated_words serial_frame calleeAddr)

set_option maxRecDepth 22000
set_option maxHeartbeats 1100000

private theorem even_return {origin s : CPU} {site off} (here : Entered origin s site off)
    (pc : origin.pc.toNat % 2 = 0) (even : off % 2 = 0) : (s.reg 1#5).toNat % 2 = 0 := by
  rw [here.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, pc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

set_option maxRecDepth 18000 in
private theorem platform {base : Addr} {c : Invocation base} {s t child : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvRotateDelta).pc)
    (path : BlsFp6MulVStandard.RISCV64.Path child s events t)
    (r : Reg) (platformReg : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | @segment curr mid out head rest image first last ih =>
    rw [rotate_image pc image] at first
    have safe : (Image.rotate image).bytes.all platformByte = true := by
      cases image with
      | wrapper => decide +kernel
      | child x => cases x <;> decide +kernel
    exact (ih (ctx.advance first)).trans (replay_platform (image := .rotate image) first ctx safe r platformReg)

theorem execution {base : Addr} (c : Invocation base) {s : CPU} {off : Nat} (d : Destination) (a : Operand)
    (apart : a.apart d = true) (here : Entered c.cpu s ⟨d, .rotate a⟩ off)
    (ctx : Context c s) (even : off % 2 = 0) (can : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical) :
    ChildResult c s (complete s) ⟨d, .rotate a⟩ (observation s) ∧
      ∃ i : Inputs s, Placed s (child s) ∧ Run s := by
  have pc : s.pc = (anchor c.cpu riscvRotateDelta).pc := here.pc
  have addr := rotate_image pc
  have placed : BlsFp6MulVStandard.RISCV64.Placed s s :=
    ⟨fun j => (addr j).symm ▸ ctx.mapped.code (.rotate j),
      fun j => (addr j).symm ▸ ctx.mapped.exec (.rotate j),
      fun j fits => by
        rw [pc]
        exact ctx.mapped.suffix true j fits,
      fun j => (addr j).symm ▸ ctx.mapped.aligned (.rotate j)⟩
  have src : input s = (layout c.cpu).address a.group a.index := here.argument0 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := here.argument1 (.target d) rfl
  have tableEq (hi : Bool) : BlsFp2MulNrStandard.RISCV64.constants (child s) hi =
      localPool c.cpu (.rotate hi) := by
    change _ = BlsFp2MulNrStandard.RISCV64.constants (rotateAnchor c.cpu) hi
    unfold BlsFp2MulNrStandard.RISCV64.constants
    rw [child_pc _ (entered_effect _), calleeAddr, pc]
    rfl
  have code (i) : nestedCode s i = (Image.rotate (.child i)).region c.cpu := by
    unfold nestedCode BlsFp2MulNrStandard.RISCV64.codeRegion
    have fixed := addr (.child i)
    change i.addr (child s) = _ at fixed
    rw [fixed]
    rfl
  have inChild (p) (h : (BlsFp6MulVStandard.RISCV64.stack s).Contains p) :=
    nested_stack_inside c here 240 (by decide) p h
  have bnd : Boundary s := {
    evenReturn := even_return here (ctx.mapped.aligned .wrapper) even
    stackValid := nested_stack_valid c here 240 (by decide)
    sourceValid := src.symm ▸ field_valid (valid_layout c) a.group a.index
    resultValid := dst.symm ▸ field_valid (valid_layout c) d.group d.index
    separate := by
      rw [src,dst]
      exact fun p h => apart_fields (valid_layout c) apart p ⟨h.2,h.1⟩
    stackSource := by
      rw [src]
      exact fun p h => field_child (valid_layout c) a.group a.index p ⟨inChild p h.1,h.2⟩
    stackResult := by
      rw [dst]
      exact fun p h => field_child (valid_layout c) d.group d.index p ⟨inChild p h.1,h.2⟩
  }
  have avail := c.stackAvailable
  have endpoint := Crypto.HMACSHA256.frame_base_end (c.cpu.reg 2) 1264 (by unfold stackBytes at avail; omega)
  let i : Inputs s := {
    stackExtent := bnd.stackValid
    stackNoWrap := by
      rw [here.pointers.work]
      change 240 ≤ (c.cpu.reg 2 - 1264#64).toNat
      unfold stackBytes at avail
      omega
    spAligned := by
      rw [here.pointers.work]
      have aligned := c.stackAligned
      change (c.cpu.reg 2 - 1264#64).toNat % 16 = 0
      omega
    pcAligned := placed.even .wrapper
    inputAligned := by rw [src]; exact address_aligned c _ _
    inputExtent := bnd.sourceValid
    canonical := src.symm ▸ can
    codeExtent := fun j => by rw [code]; exact (c.placement (.rotate (.child j))).window.noWrap
    tableExtent := fun hi => (tableEq hi).symm ▸ (c.localWindow (.rotate hi)).extent
    tableAligned := fun hi => by rw [tableEq]; exact (c.localWindow (.rotate hi)).aligned
    stackInput := bnd.stackSource
    stackCode := fun j p h => c.separated p (.inr (child_inside c p (inChild p h.1)))
      (.inl ⟨.rotate (.child j),code j ▸ h.2⟩)
    stackTable := fun hi p h => c.separated p (.inr (child_inside c p (inChild p h.1)))
      (.inr (.inl (.inr ⟨.rotate hi,tableEq hi ▸ h.2⟩)))
    readInput := by
      rw [src]
      intro p hit
      apply ctx.canRead
      have inside := field_inside (valid_layout c) a.group a.index p hit
      cases a with
      | other => exact c.readOther p inside
      | input => exact c.readInput p inside
      | result => exact c.readOutput p inside
      | scratch => exact c.readStack p (work_inside c p inside)
      | sums => exact c.readStack p (sums_inside c p inside)
    readStack := fun p h => ctx.canRead p (c.readStack p (child_inside c p (inChild p h)))
    writeStack := fun p h => ctx.canWrite p (c.writeStack p (child_inside c p (inChild p h)))
    readTable := fun hi p h => ctx.canRead p (c.readConstants p (.inr ⟨.rotate hi, tableEq hi ▸ h⟩))
    tableWords := fun hi => by
      have same : BlsFpPow.RISCV64.Standard.ReadSame s.mem c.cpu.mem (localPool c.cpu (.rotate hi)) :=
        fun p h => ctx.constant p (.inr ⟨.rotate hi,h⟩)
      rw [tableEq]
      exact (same.limbs (c.localWindow (.rotate hi)).extent (by cases hi <;> exact Nat.le_refl 48)).trans (c.localMatch (.rotate hi))
  }
  have grants : BlsFp6MulVStandard.RISCV64.Permissions s s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [src]; exact operand_read_at c ctx a
    · rw [dst]; exact destination_write_at c ctx d
    · exact fun hi => range_read (i.tableExtent hi) (i.tableAligned hi) (i.readTable hi)
    · exact range_read bnd.stackValid (nested_stack_alignment c here 240 (by decide)) i.readStack
    · exact range_write bnd.stackValid (nested_stack_alignment c here 240 (by decide)) i.writeStack
  have first := start_path s placed grants
  have atChild := (first.append (call_path s (first.keeps_placed placed))).keeps_placed placed
  have native := BlsFp6MulVStandard.RISCV64.run s bnd i placed grants
  obtain ⟨path, finalCtx⟩ := embed_rotate ctx pc native.path
  refine ⟨⟨path, finalCtx, ⟨?_, ?_⟩, native.abi.returns, native.abi.stack,
    restored_frame native.abi.saved (fun r h => platform ctx pc native.path r h)⟩, i, atChild, native⟩
  · change (readFp6 (complete s).mem ((layout c.cpu).address d.group d.index)).values = _
    rw [← dst, native.abi.memory, rotated_words s bnd native.child i native.rotation, src]
    change (BlsFp6MulV.rotate (readFp6 s.mem ((layout c.cpu).address a.group a.index))).values =
      fromFp6 (toFp6 (readFp6 s.mem ((layout c.cpu).address a.group a.index)).bytes).mulByV
    exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p childAway outputAway
    have noStack : ¬(BlsFp6MulVStandard.RISCV64.stack s).Contains p := fun h => childAway (inChild p h)
    have noOutput : ¬(fullRegion (output s)).Contains p := by
      rw [dst]; exact outputAway
    exact serial_frame s bnd i native p (fun h => h.elim noOutput noStack)

end Crypto.BlsFp12MulStandard.RISCV64.Rotate
