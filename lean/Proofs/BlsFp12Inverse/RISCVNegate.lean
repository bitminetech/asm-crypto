import Proofs.BlsFp12Inverse.RISCVMultiply
import Proofs.BlsFp12Inverse.Values
import Proofs.BlsFp6NegStandard.RISCVTrace
import Proofs.BlsFp6NegStandard.RISCVReturn
import Proofs.BlsFp12Mul.RISCVBinary

namespace Crypto.BlsFp12Inverse.RISCV64.Neg

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6NegStandard.RISCV64 (Boundary destination left stack observation fullRun)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFp12Mul.RISCV64 (lane_bound)
open Crypto.BlsFp12Mul.RISCV64 (platformByte)

private theorem linked_pool {outer s : CPU} (pc : s.pc = (anchor outer riscvNegDelta).pc) :
    BlsFp6NegStandard.RISCV64.constants s = localPool outer .negate := by
  unfold BlsFp6NegStandard.RISCV64.constants BlsFp6NegStandard.RISCV64.calleeAddr
  rw [pc]
  rfl

private theorem even_return {origin s : CPU} {site off} (here : Entered origin s site off)
    (pc : origin.pc.toNat % 2 = 0) (even : off % 2 = 0) : (s.reg 1#5).toNat % 2 = 0 := by
  rw [here.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, pc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

set_option maxRecDepth 18000 in
private theorem platform {base : Addr} {c : Invocation base} {s t child : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvNegDelta).pc)
    (path : BlsFp6NegStandard.RISCV64.Path child s events t)
    (r : Reg) (platformReg : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | @segment curr mid out head rest image first last ih =>
    rw [negate_image pc image] at first
    have safe : (Image.negate image).bytes.all platformByte = true := by
      cases image <;> decide +kernel
    exact (ih (ctx.advance first)).trans (replay_platform (image := .negate image) first ctx safe r platformReg)

attribute [local irreducible] fullRun

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem execute {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (d : Destination) (a : Operand) (here : Entered c.cpu s ⟨d, .negate a⟩ off)
    (ctx : Context c s) (even : off % 2 = 0)
    (apart : a.apart d = true)
    (can : (coefficients (layout c.cpu) s.mem a.group a.index).canonical) :
    ChildResult c s (fullRun s) ⟨d, .negate a⟩ (observation s) ∧ Boundary s := by
  have pc : s.pc = (anchor c.cpu riscvNegDelta).pc := here.pc
  have placed : BlsFp6NegStandard.RISCV64.Placed s s := by
    constructor <;> intro i <;> rw [negate_image pc i]
    · exact ctx.mapped.code (.negate i)
    · exact ctx.mapped.exec (.negate i)
    · exact ctx.mapped.aligned (.negate i)
  have dst : destination s = (layout c.cpu).field d.group d.index :=
    congrArg fullRegion (here.argument1 (.target d) rfl)
  have src : left s = (layout c.cpu).field a.group a.index :=
    congrArg fullRegion (here.argument0 (.source a) rfl)
  have table : BlsFp6NegStandard.RISCV64.constants s = localPool c.cpu .negate := linked_pool pc
  have within (p : Addr) (hit : (stack s).Contains p) : (layout c.cpu).child.Contains p :=
    nested_stack_inside c here 224 (by decide) p hit
  have bnd : Boundary s := {
    evenPC := placed.even .caller
    evenLink := even_return here (ctx.mapped.aligned .wrapper) even
    dstValid := dst.symm ▸ field_valid (valid_layout c) d.group d.index
    leftValid := src.symm ▸ field_valid (valid_layout c) a.group a.index
    stackValid := nested_stack_valid c here 224 (by decide)
    constantsValid := table.symm ▸ (c.localWindow .negate).extent
    separateLeft := fun p h => field_child (valid_layout c) a.group a.index p ⟨within p h.1, src ▸ h.2⟩
    separateOutput := fun p h => field_child (valid_layout c) d.group d.index p ⟨within p h.1, dst ▸ h.2⟩
    separateTable := fun p h => c.separated p (.inr (child_inside c p (within p h.1)))
      (.inr (.inl (.inr (.inr ⟨.negate, table ▸ h.2⟩))))
    outputTable := fun p h => c.separated p (output_exclusive c d p (dst ▸ h.1))
      (.inr (.inl (.inr (.inr ⟨.negate, table ▸ h.2⟩))))
    disjointInput := by rw [dst, src]; exact fun p h => apart_fields (valid_layout c) apart p ⟨h.2,h.1⟩
    leftCanonical := by intro i; rw [src]; exact lane_bound can i
    modulus := table.symm ▸ (by
      have same : Crypto.BlsFpPow.RISCV64.Standard.ReadSame s.mem c.cpu.mem (localPool c.cpu .negate) :=
        fun p h => ctx.constant p (.inr (.inr ⟨.negate,h⟩))
      exact (same.limbs (c.localWindow .negate).extent (by decide : 48 ≤ 48)).trans (c.localMatch .negate))
  }
  have grants : BlsFp6NegStandard.RISCV64.Permissions s s := {
    left := src.symm ▸ operand_read_at c ctx a
    result := dst.symm ▸ destination_write_at c ctx d
    table := table.symm ▸ BlsFp2Inverse.RISCV64.range_read (c.localWindow .negate).extent
      (c.localWindow .negate).aligned (fun p h => ctx.canRead p (c.readConstants p (.inr (.inr ⟨.negate,h⟩))))
    stackRead := BlsFp2Inverse.RISCV64.range_read bnd.stackValid (nested_stack_alignment c here 224 (by decide))
      (fun p h => ctx.canRead p (c.readStack p (child_inside c p (within p h))))
    stackWrite := BlsFp2Inverse.RISCV64.range_write bnd.stackValid (nested_stack_alignment c here 224 (by decide))
      (fun p h => ctx.canWrite p (c.writeStack p (child_inside c p (within p h))))
  }
  have walk := BlsFp6NegStandard.RISCV64.run s bnd placed grants
  obtain ⟨linked, finalCtx⟩ := embed_negate ctx pc walk
  have numeric := BlsFp6NegStandard.RISCV64.serial_reference s bnd
  have serial := BlsFp6NegStandard.RISCV64.serial s bnd
  refine ⟨⟨linked, finalCtx, ⟨?_, ?_⟩, serial.pc, serial.stack, restored_frame serial.restored
    (fun r arb => platform ctx pc walk r arb)⟩, bnd⟩
  · unfold BlsFp6NegStandard.RISCV64.leftInput at numeric
    rw [dst, src] at numeric
    change (readFp6 (fullRun s).mem ((layout c.cpu).address d.group d.index)).values =
      fromFp6 (-(read (layout c.cpu) s.mem a))
    exact numeric.trans (value_neg _ can).symm
  · intro p noChild noDest
    exact serial.frame p (fun h => noDest (dst ▸ h)) (fun h => noChild (within p h))

end Crypto.BlsFp12Inverse.RISCV64.Neg
