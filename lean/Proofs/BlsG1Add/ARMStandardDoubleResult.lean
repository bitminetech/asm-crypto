import Proofs.BlsG1Add.ARMStandardDoubleCall
import Proofs.Poly1305.ARM64LinkedPermissions

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64 (layout)
open Crypto.BlsG1Double (Operation)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (local_keeps_read)
open Crypto.BlsG1Double (pointValue readPoint pointRegion)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem family_keeps_read {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : FamilyPath base s events t) (p : Word) (n : Nat) (ok : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact ok
  | step grant _ _ _ _ ih =>
    apply ih
    cases grant with
    | localStep allowed => exact local_keeps_read _ allowed _ _ _ ok
    | call => exact ok
    | pure effect => rwa [effect.keepsMemory]

structure Doubled {base : Word} (parent : Invocation base) (before after : Arm64.State) : Prop where
  continuation : AtWrapper base parent.cpu after 520
  value : pointValue after.mem ((layout parent.cpu).work + 288#64) =
    BlsG1Double.reference (readPoint before.mem (layout parent.cpu).first)
  frame : ∀ p, ¬(pointRegion ((layout parent.cpu).work + 288#64)).Contains p →
    ¬(BlsG1Double.Standard.ARM64.stackRegion before).Contains p → after.mem.cells p = before.mem.cells p

theorem run_double {base : Word} (parent : Invocation base) {s : Arm64.State}
    (ready : AtDouble base parent.cpu s) :
    ∃ out events, FamilyPath base s events out ∧ Doubled parent s out ∧
      ∃ (child : BlsG1Double.Standard.ARM64.Invocation (doubleBase base)) (restricted : Arm64.State),
        child.cpu = view (nestedScope base s) s ∧
        BlsG1Double.Standard.ARM64.Transcript (doubleBase base) child.cpu restricted events := by
  let child := doubleInvocation parent ready
  obtain ⟨out, events, run, small, transcript, correct, returned, untouched⟩ :=
    double_path (a := s) child rfl
  have dst : (BlsG1Double.Standard.ARM64.layout child.cpu).destination =
      (layout parent.cpu).work + 288#64 := by
    change (view (nestedScope base s) s).readReg64 .x1 = _
    rw [view_reg, ready.dst]
  have src : (BlsG1Double.Standard.ARM64.layout child.cpu).source = (layout parent.cpu).first := by
    change (view (nestedScope base s) s).readReg64 .x0 = _
    rw [view_reg, ready.src]
  have same (p : Word) (notDst : ¬(pointRegion ((layout parent.cpu).work + 288#64)).Contains p)
      (notStack : ¬(BlsG1Double.Standard.ARM64.stackRegion s).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply untouched
    change ¬((pointRegion (s.readReg64 .x1)).Contains p ∨ (BlsG1Double.Standard.ARM64.stackRegion s).Contains p)
    rw [ready.dst]
    exact not_or.mpr ⟨notDst, notStack⟩
  have pool (op : Operation) (p : Word) (held : (constantPool base op).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply same p
    · intro hit
      apply parent.stackPool op p ⟨?_, held⟩
      rw [← ready.dst] at hit
      change (pointRegion (BlsG1Double.Standard.ARM64.layout s).destination).Contains p at hit
      rw [double_output ready] at hit
      exact BlsFp12Conjugate.slice_inside _ _ _ parent.stackValid (by change _ ≤ 1424; decide) (by decide) p hit
    · intro hit
      apply parent.stackPool op p ⟨?_, held⟩
      rw [double_stack ready] at hit
      exact BlsFp12Conjugate.slice_inside _ _ _ parent.stackValid (by change _ ≤ 1424; decide) (by decide) p hit
  have context : Context base parent.cpu out := by
    refine ⟨fun p => (run.keeps_permissions p).trans (ready.context.perms p),
      fun p n read => family_keeps_read run p n (ready.context.readable p n read), ?_, ?_⟩
    · intro op
      rw [← ready.context.modulus op]
      have valid : (BlsFp2Mul.fieldRegion (constantPool base op).base).Valid := by
        have fit := parent.poolValid op
        have size : 48 ≤ (constantPool base op).bytes := by cases op <;> simp [constantPool]
        change (constantPool base op).base.toNat + (constantPool base op).bytes ≤ 2^64 at fit
        change (constantPool base op).base.toNat + 48 ≤ 2^64
        omega
      apply read_field_agree _ valid
      intro p hit
      apply pool op
      have size : 48 ≤ (constantPool base op).bytes := by cases op <;> simp [constantPool]
      change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat + 48 at hit
      change (constantPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (constantPool base op).base.toNat + (constantPool base op).bytes
      omega
    · rw [← ready.context.inverse]
      apply read64_eq_of_cells
      intro j
      apply pool .mul
      rw [show 48#64 = BitVec.ofNat 64 48 by rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (parent.poolValid .mul) _ (by change 48+j.val < 56; have := j.isLt; omega)
  have pc := correct.caller.returns
  have stack := correct.caller.stack
  have live := correct.caller.live
  rw [returned, view_pc] at pc
  rw [returned, view_sp] at stack
  rw [returned, view_live] at live
  change out.pc = (view (nestedScope base s) s).readReg64 .lr at pc
  change out.sp = s.sp at stack
  rw [view_reg] at pc
  have keep19 := correct.caller.saved 2
  have keep20 := correct.caller.saved 3
  have keep21 := correct.caller.saved 4
  rw [returned, view_reg] at keep19 keep20 keep21
  change out.readReg64 .x19 = (view (nestedScope base s) s).readReg64 .x19 at keep19
  change out.readReg64 .x20 = (view (nestedScope base s) s).readReg64 .x20 at keep20
  change out.readReg64 .x21 = (view (nestedScope base s) s).readReg64 .x21 at keep21
  rw [view_reg] at keep19 keep20 keep21
  have continuation : AtWrapper base parent.cpu out 520 :=
    ⟨⟨keep19.trans ready.pointers.first, keep20.trans ready.pointers.second,
        keep21.trans ready.pointers.dst, stack.trans ready.pointers.work⟩,
      pc.trans ready.lr, live, fun image => run.keeps_code (ready.loaded image), context⟩
  have result := correct.value
  rw [src, dst, returned, view_mem] at result
  change pointValue (BlsFp6Mul.RISCV64.restrictMem (nestedScope base s) out.mem)
      ((layout parent.cpu).work + 288#64) =
    BlsG1Double.reference (readPoint (BlsFp6Mul.RISCV64.restrictMem (nestedScope base s) s.mem)
      (layout parent.cpu).first) at result
  simp only [pointValue, fieldValue, readPoint, readWords_restricted] at result
  exact ⟨out, events, run, ⟨continuation, result, same⟩, child, small, rfl, transcript⟩

end Crypto.BlsG1Add.Standard.ARM64
