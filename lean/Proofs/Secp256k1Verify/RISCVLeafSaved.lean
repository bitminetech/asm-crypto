import Proofs.Secp256k1Verify.RISCVLeafReplay

namespace Crypto.Secp256k1.Verify.RISCV64
open Sign (order same_limbs)
open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 renaming execute → runField
open Crypto.P256.PointLoad.RISCV64 (fieldRead)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModMul.RISCV64 (load_limbs_outside read_outside_stack constantRegion rightRegion)
open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect reorder_memory)
open PointAdd.RISCV64 (fieldRun fieldCode Operands)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

private theorem lift_execute (ops : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = runField ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change Crypto.P256.ModAdd.RISCV64.execute (tail.map Crypto.AES128CTR.RISCV64.Op.core) (op.step s) =
      runField tail (op.step s)
    exact ih _

private theorem untouched (op : FieldOp) (s : CPU) (r : Reg)
    (test : (fieldCode op).all (fun i => !(i.registerTarget == some r)) = true) : (fieldRun op s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro instruction member touches
  have known := List.all_eq_true.mp test instruction member
  simp [touches] at known


private theorem restore_output (s : CPU) (args : Operands .mul s) :
    (fieldRun .mul s).reg 19 = s.reg 19 := by
  obtain ⟨reg,inv⟩ := args.multiply rfl
  let u := reordered s
  have m := load_limbs_outside u reg.stack (constantRegion u) reg.constants reg.constantsSeparate
    (by change 32 ≤ 40; decide)
  have b := load_limbs_outside u reg.stack (rightRegion u) reg.right reg.rightSeparate
    (by change 32 ≤ 32; decide)
  have n := read_outside_stack u reg.stack (constantRegion u) reg.constants reg.constantsSeparate 32
    (by change 32+8 ≤ 40; decide)
  have ready : Crypto.P256.ModMul.RISCV64.Inputs u := by
    constructor
    · change Crypto.P256.ModMul.Modulus _ _
      rw [Crypto.P256.ModMul.RISCV64.initialModulus,Crypto.P256.ModMul.RISCV64.initialInverse]
      have lit : Crypto.P256.ModMul.Modulus (fieldRead u 13).value (u.mem.read64 (u.reg 13 + 32#64)).toNat := by
        simpa (config := {decide := true}) [u,fieldRead,reorder_effect,reorder_memory] using inv
      exact (congrArg Crypto.P256.ModAdd.Words.value m).symm ▸ (congrArg BitVec.toNat n).symm ▸ lit
    · have lt : (fieldRead u 12).value < (fieldRead u 13).value := by
        simpa (config := {decide := true}) [u,fieldRead,reorder_effect,reorder_memory] using args.right
      exact lt_of_eq_of_lt (congrArg Crypto.P256.ModAdd.Words.value b)
        (lt_of_lt_of_eq lt (congrArg Crypto.P256.ModAdd.Words.value m).symm)
  obtain ⟨words,out⟩ := Crypto.P256.ModMul.RISCV64.computed_output u ready
  have kept := Crypto.P256.ModMul.RISCV64.restore_saved u _ words reg out (19,3) (by decide +kernel)
  change (Crypto.P256.ModAdd.RISCV64.execute
    (Crypto.Ed25519.ScalarMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core) s).reg 19 = _
  rw [lift_execute,Crypto.Ed25519.ScalarMul.RISCV64.execute_eq]
  simpa (config := {decide := true}) [u,reorder_effect] using kept

theorem leaf_saved {s : CPU} {j : Fin 8} (args : Operands (fieldKind j) s) :
    let t := fieldRun (fieldKind j) s
    t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧ t.reg 21 = s.reg 21 ∧
    t.reg 22 = s.reg 22 ∧ t.reg 23 = s.reg 23 ∧ t.reg 25 = s.reg 25 := by
  dsimp only
  rcases field_kind j with add|mul
  · rw [add]
    exact ⟨untouched .add s 19 (by decide +kernel),
      untouched .add s 20 (by decide +kernel),
      untouched .add s 21 (by decide +kernel),
      untouched .add s 22 (by decide +kernel),
      untouched .add s 23 (by decide +kernel),
      untouched .add s 25 (by decide +kernel)⟩
  · rw [mul] at args ⊢
    exact ⟨restore_output s args,
      untouched .mul s 20 (by decide +kernel),
      untouched .mul s 21 (by decide +kernel),
      untouched .mul s 22 (by decide +kernel),
      untouched .mul s 23 (by decide +kernel),
      untouched .mul s 25 (by decide +kernel)⟩

open Crypto.RISCV64 (Access Width)

theorem leaf_access {bytes base s events t}
    (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted t.mem = true := by
  induction path with
  | nil => exact allowed
  | @step s t op events _ _ _ ih => exact ih (op.permitted_after s access allowed)

theorem leaf_window {bytes base s events t sp}
    (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    (w : NativeWindow s.mem sp 992) : NativeWindow t.mem sp 992 := by
  refine ⟨w.toSpace,?_,?_⟩
  · intro p inside
    have a : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using w.input p inside
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using leaf_access path _ a
  · intro p inside
    have a : (Access.write p .byte).permitted s.mem = true := by
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using w.output p inside
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using leaf_access path _ a

end Crypto.Secp256k1.Verify.RISCV64
