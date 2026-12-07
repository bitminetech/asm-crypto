import Proofs.BlsFp12Inverse.RISCVChildSupport
import Proofs.BlsFp12Inverse.Values
import Proofs.BlsFp6MulV.RISCVTrace

namespace Crypto.BlsFp12Inverse.RISCV64.Rotate

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.BlsFp12Mul.RISCV64 (platformByte)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6MulV.RISCV64
  (input output table Boundary Run observation complete rotated_words kept_frame calleeAddr)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

private theorem even_return {origin s : CPU} {site off} (here : Entered origin s site off)
    (pc : origin.pc.toNat % 2 = 0) (even : off % 2 = 0) : (s.reg 1#5).toNat % 2 = 0 := by
  rw [here.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, pc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

set_option maxRecDepth 18000 in
private theorem platform {base : Addr} {c : Invocation base} {s t child : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvRotateDelta).pc)
    (path : BlsFp6MulV.RISCV64.Path child s events t)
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
    (here : Entered c.cpu s ⟨d, .rotate a⟩ off)
    (ctx : Context c s) (even : off % 2 = 0) (can : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical) :
    ChildResult c s (complete s) ⟨d, .rotate a⟩ (observation s) ∧
      Boundary s ∧ Run s := by
  have pc : s.pc = (anchor c.cpu riscvRotateDelta).pc := here.pc
  have addr := rotate_image pc
  have placed : BlsFp6MulV.RISCV64.Placed s s :=
    ⟨fun j => (addr j).symm ▸ ctx.mapped.code (.rotate j),
      fun j => (addr j).symm ▸ ctx.mapped.exec (.rotate j),
      fun j => (addr j).symm ▸ ctx.mapped.aligned (.rotate j)⟩
  have src : input s = (layout c.cpu).address a.group a.index := here.argument1 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := here.argument0 (.target d) rfl
  have tableEq : table s = shortPool c.cpu := by
    rw [table, calleeAddr, pc]
    simp only [shortPool, mulPool, BlsFp6Mul.RISCV64.constants, anchor, slice, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have inChild (p : Addr) (hit : (BlsFp6MulV.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    nested_stack_inside c here 368 (by decide) p hit
  have inside (p : Addr) (hit : (table s).Contains p) : (mulPool c.cpu).Contains p :=
    short_pool_inside c.cpu p (tableEq ▸ hit)
  have bnd : Boundary s := by
    refine {
      evenPC := placed.even .wrapper
      evenReturn := even_return here (ctx.mapped.aligned .wrapper) even
      stackValid := nested_stack_valid c here 368 (by decide)
      sourceValid := src.symm ▸ field_valid (valid_layout c) a.group a.index
      resultValid := dst.symm ▸ field_valid (valid_layout c) d.group d.index
      tableValid := tableEq.symm ▸ short_pool_valid c
      shares := ?_
      stackSource := ?_
      stackResult := ?_
      stackTable := fun p h => c.separated p (.inr (child_inside c p (inChild p h.1))) (.inr (.inl (.inr (inside p h.2))))
      resultTable := ?_
      canonical := src.symm ▸ can
      modulus := ?_
    }
    · rw [src, dst]
      exact destination_alias _ (valid_layout c) d a
    · rw [src]
      exact fun p h => field_child (valid_layout c) a.group a.index p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      exact fun p h => field_child (valid_layout c) d.group d.index p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      exact fun p h => c.separated p (output_exclusive c d p h.1) (.inr (.inl (.inr (inside p h.2))))
    · rw [tableEq]
      exact short_pool_matches c ctx
  have grants : BlsFp6MulV.RISCV64.Permissions s s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [src]
      exact operand_read_at c ctx a
    · rw [dst]
      exact destination_write_at c ctx d
    · rw [tableEq]
      exact short_pool_read c ctx
    · exact range_read bnd.stackValid (nested_stack_alignment c here 368 (by decide))
        (fun p h => ctx.canRead p (c.readStack p (child_inside c p (inChild p h))))
    · exact range_write bnd.stackValid (nested_stack_alignment c here 368 (by decide))
        (fun p h => ctx.canWrite p (c.writeStack p (child_inside c p (inChild p h))))
  have native := BlsFp6MulV.RISCV64.run s bnd placed grants
  obtain ⟨path, finalCtx⟩ := embed_rotate ctx pc native.path
  refine ⟨⟨path, finalCtx, ⟨?_, ?_⟩, native.abi.returns, native.abi.stack,
    restored_frame native.abi.saved (fun r h => platform ctx pc native.path r h)⟩, bnd, native⟩
  · change (readFp6 (complete s).mem ((layout c.cpu).address d.group d.index)).values = _
    rw [← dst, native.abi.memory, rotated_words s bnd native.child native.rotation, src]
    change (BlsFp6MulV.rotate (readFp6 s.mem ((layout c.cpu).address a.group a.index))).values =
      fromFp6 (toFp6 (readFp6 s.mem ((layout c.cpu).address a.group a.index)).bytes).mulByV
    exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p childAway outputAway
    have noStack : ¬(BlsFp6MulV.RISCV64.stack s).Contains p := fun h => childAway (inChild p h)
    have noOutput : ¬(fullRegion (output s)).Contains p := by
      rw [dst]; exact outputAway
    rw [native.abi.memory, native.rotation.memory]
    refine (BlsFp6MulV.rotation_outside _ _ _ _ p bnd.resultValid noOutput).trans
      ((native.child.outside p ?_ ?_).trans ?_)
    · exact fun h => noStack (slice_inside _ 0 160 bnd.stackValid (by change 160 ≤ 368; decide) (by decide) _ h)
    · exact fun h => noStack (slice_inside _ 160 96 bnd.stackValid (by change 160+96 ≤ 368; decide) (by decide) _ h)
    · exact kept_frame _ bnd p (fun h => noStack (slice_inside _ 256 112 bnd.stackValid
        (by change 256+112 ≤ 368; decide) (by decide) _ h))

end Crypto.BlsFp12Inverse.RISCV64.Rotate
