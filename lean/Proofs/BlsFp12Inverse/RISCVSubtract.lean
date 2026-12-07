import Proofs.BlsFp12Inverse.RISCVChildSupport
import Proofs.BlsFp12Inverse.Values
import Proofs.BlsFp6Sub.RISCVTrace
import Proofs.BlsFp6Sub.RISCVReturn
import Proofs.BlsFp12Mul.RISCVBinary

namespace Crypto.BlsFp12Inverse.RISCV64.Sub

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Sub.RISCV64 (Boundary destination left right stack observation fullRun)
open Crypto.BlsFp12Mul (value_sub)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFp12Mul.RISCV64 (lane_bound)
open Crypto.BlsFp12Mul.RISCV64 (platformByte)

private theorem linked_pool {outer s : CPU} (here : s.pc = (anchor outer riscvSubDelta).pc) :
    BlsFp6Sub.RISCV64.constants s = shortPool outer := by
  change (⟨s.pc + BitVec.ofInt 64 BlsFp6Sub.riscvReferenceDelta +
    BitVec.ofInt 64 BlsFp2Sub.riscvReferenceDelta + BitVec.ofNat 64 BlsFpSub.riscvModulusOffset, 48⟩ : Region) =
    ⟨outer.pc + BitVec.ofInt 64 riscvMulDelta + BitVec.ofInt 64 BlsFp6Mul.riscvMulDelta + 34520#64, 48⟩
  rw [here]
  simp only [anchor, BitVec.add_assoc]
  rfl

private theorem even_return {origin s : CPU} {site off} (here : Entered origin s site off)
    (pc : origin.pc.toNat % 2 = 0) (even : off % 2 = 0) : (s.reg 1#5).toNat % 2 = 0 := by
  rw [here.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, pc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

set_option maxRecDepth 18000 in
private theorem platform {base : Addr} {c : Invocation base} {s t child : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvSubDelta).pc)
    (path : BlsFp6Sub.RISCV64.Path child s events t)
    (r : Reg) (platformReg : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | @segment curr mid out head rest image first last ih =>
    rw [subtract_image pc image] at first
    have safe : (Image.subtract image).bytes.all platformByte = true := by
      cases image <;> decide +kernel
    exact (ih (ctx.advance first)).trans (replay_platform (image := .subtract image) first ctx safe r platformReg)

attribute [local irreducible] fullRun

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem execute {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (d : Destination) (a b : Operand) (here : Entered c.cpu s ⟨d, .subtract a b⟩ off)
    (ctx : Context c s) (even : off % 2 = 0)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    ChildResult c s (fullRun s) ⟨d, .subtract a b⟩ (observation s) ∧ Boundary s := by
  have pc : s.pc = (anchor c.cpu riscvSubDelta).pc := here.pc
  have placed : BlsFp6Sub.RISCV64.Placed s s := by
    constructor <;> intro i <;> rw [subtract_image pc i]
    · exact ctx.mapped.code (.subtract i)
    · exact ctx.mapped.exec (.subtract i)
    · exact ctx.mapped.aligned (.subtract i)
  have dst : destination s = (layout c.cpu).field d.group d.index :=
    congrArg fullRegion (here.argument0 (.target d) rfl)
  have src : left s = (layout c.cpu).field a.group a.index :=
    congrArg fullRegion (here.argument1 (.source a) rfl)
  have rhs : right s = (layout c.cpu).field b.group b.index :=
    congrArg fullRegion (here.argument2 (.source b) rfl)
  have table : BlsFp6Sub.RISCV64.constants s = shortPool c.cpu := linked_pool pc
  have within (p : Addr) (hit : (stack s).Contains p) : (layout c.cpu).child.Contains p :=
    nested_stack_inside c here 224 (by decide) p hit
  have bnd : Boundary s := {
    evenPC := placed.even .caller
    evenLink := even_return here (ctx.mapped.aligned .wrapper) even
    dstValid := dst.symm ▸ field_valid (valid_layout c) d.group d.index
    leftValid := src.symm ▸ field_valid (valid_layout c) a.group a.index
    rightValid := rhs.symm ▸ field_valid (valid_layout c) b.group b.index
    stackValid := nested_stack_valid c here 224 (by decide)
    constantsValid := table.symm ▸ short_pool_valid c
    separateLeft := fun p h => field_child (valid_layout c) a.group a.index p ⟨within p h.1, src ▸ h.2⟩
    separateRight := fun p h => field_child (valid_layout c) b.group b.index p ⟨within p h.1, rhs ▸ h.2⟩
    separateOutput := fun p h => field_child (valid_layout c) d.group d.index p ⟨within p h.1, dst ▸ h.2⟩
    separateTable := fun p h => c.separated p (.inr (child_inside c p (within p h.1)))
      (.inr (.inl (.inr (short_pool_inside c.cpu p (table ▸ h.2)))))
    outputTable := fun p h => c.separated p (output_exclusive c d p (dst ▸ h.1))
      (.inr (.inl (.inr (short_pool_inside c.cpu p (table ▸ h.2)))))
    aliasLeft := by rw [dst, src]; exact destination_alias _ (valid_layout c) d a
    aliasRight := by rw [dst, rhs]; exact destination_alias _ (valid_layout c) d b
    leftCanonical := by intro i; rw [src]; exact lane_bound ca i
    rightCanonical := by intro i; rw [rhs]; exact lane_bound cb i
    modulus := table.symm ▸ short_pool_matches c ctx
  }
  have grants : BlsFp6Sub.RISCV64.Permissions s s := {
    left := src.symm ▸ operand_read_at c ctx a
    right := rhs.symm ▸ operand_read_at c ctx b
    result := dst.symm ▸ destination_write_at c ctx d
    table := table.symm ▸ short_pool_read c ctx
    stackRead := BlsFp2Inverse.RISCV64.range_read bnd.stackValid (nested_stack_alignment c here 224 (by decide))
      (fun p h => ctx.canRead p (c.readStack p (child_inside c p (within p h))))
    stackWrite := BlsFp2Inverse.RISCV64.range_write bnd.stackValid (nested_stack_alignment c here 224 (by decide))
      (fun p h => ctx.canWrite p (c.writeStack p (child_inside c p (within p h))))
  }
  have walk := BlsFp6Sub.RISCV64.run s bnd placed grants
  obtain ⟨linked, finalCtx⟩ := embed_subtract ctx pc walk
  have numeric := BlsFp6Sub.RISCV64.serial_reference s bnd
  have serial := BlsFp6Sub.RISCV64.serial s bnd
  refine ⟨⟨linked, finalCtx, ⟨?_, ?_⟩, serial.pc, serial.stack, restored_frame serial.restored
    (fun r arb => platform ctx pc walk r arb)⟩, bnd⟩
  · unfold BlsFp6Sub.RISCV64.leftInput BlsFp6Sub.RISCV64.rightInput at numeric
    rw [dst, src, rhs] at numeric
    change (readFp6 (fullRun s).mem ((layout c.cpu).address d.group d.index)).values =
      fromFp6 (read (layout c.cpu) s.mem a - read (layout c.cpu) s.mem b)
    exact numeric.trans (value_sub _ _ ca cb).symm
  · intro p noChild noDest
    exact serial.frame p (fun h => noDest (dst ▸ h)) (fun h => noChild (within p h))

end Crypto.BlsFp12Inverse.RISCV64.Sub
