import Proofs.Secp256k1LiftX.RISCVCall

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_memory reorder_effect)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.P256.PointLoad.RISCV64 (fieldRead fieldMemory)
open Crypto.RISCV64 (CPU Memory Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute Replay align_link)
open Crypto.P256.ModAdd (Words selectLimbs selectLimbs_value subtractResidues subtractResidues_value)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.ModMul.RISCV64 (Footprints savedMemory stackRegion leftRegion rightRegion constantRegion
  load_limbs_outside read_outside_stack initialModulus initialInverse initialLeft initialRight)
open EthLib.Base.ByteOrder (toLE ofLE)

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

open Crypto.Secp256k1.PointAdd.RISCV64 (fieldRun fieldCode Operands)

private theorem lift_execute (ops : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change Crypto.P256.ModAdd.RISCV64.execute (tail.map Crypto.AES128CTR.RISCV64.Op.core) (op.step s) =
      execute tail (op.step s)
    exact ih _

private theorem untouched (op : FieldOp) (s : CPU) (r : Reg)
    (test : (fieldCode op).all (fun i => !(i.registerTarget == some r)) = true) : (fieldRun op s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro instruction member touches
  have known := List.all_eq_true.mp test instruction member
  simp [touches] at known

private theorem initial_values (s : CPU) (regions : Footprints s) :
    initialModulus s = (fieldRead s 13).value ∧
      initialLeft s = (fieldRead s 11).value ∧
      initialRight s = (fieldRead s 12).value ∧ initialInverse s = (s.mem.read64 (s.reg 13 + 32#64)).toNat := by
  have m := load_limbs_outside s regions.stack (constantRegion s) regions.constants regions.constantsSeparate (by change 32 ≤ 40; decide)
  have a := load_limbs_outside s regions.stack (leftRegion s) regions.left regions.leftSeparate (by change 32 ≤ 32; decide)
  have b := load_limbs_outside s regions.stack (rightRegion s) regions.right regions.rightSeparate (by change 32 ≤ 32; decide)
  have inv := read_outside_stack s regions.stack (constantRegion s) regions.constants regions.constantsSeparate 32 (by change 32 + 8 ≤ 40; decide)
  exact ⟨congrArg Words.value m, congrArg Words.value a, congrArg Words.value b, congrArg BitVec.toNat inv⟩


private theorem mul_keeps (s : CPU) (args : Crypto.P256.PointLoad.RISCV64.Operands .mul s) :
    (Crypto.P256.PointLoad.RISCV64.fieldRun .mul s).reg 19 = s.reg 19 := by
  obtain ⟨regions, modulus⟩ := args.multiply rfl
  obtain ⟨m, a, b, inverse⟩ := initial_values s regions
  have inputs : Crypto.P256.ModMul.RISCV64.Inputs s := by
    constructor
    · rw [m, inverse]
      exact modulus
    · rw [m, b]
      exact args.right
  obtain ⟨words, out⟩ := Crypto.P256.ModMul.RISCV64.computed_output s inputs
  have saved := Crypto.P256.ModMul.RISCV64.restore_saved s _ words regions out (19, 3) (by decide +kernel)
  rw [show Crypto.P256.PointLoad.RISCV64.fieldRun .mul s = execute Crypto.P256.ModMul.RISCV64.program s from lift_execute _ s]
  exact saved

private theorem multiply_tag (s : CPU) (args : Operands .mul s) : (fieldRun .mul s).reg 19 = s.reg 19 := by
  obtain ⟨footprint, inverse⟩ := args.multiply rfl
  have inputs : Crypto.P256.PointLoad.RISCV64.Operands .mul (reordered s) := by
    refine ⟨?_, ?_, ?_, fun _ => ⟨footprint, ?_⟩⟩
    · simpa (config := {decide := true}) [fieldRead, reorder_memory, reorder_effect] using args.left
    · simpa (config := {decide := true}) [fieldRead, reorder_memory, reorder_effect] using args.right
    · simpa (config := {decide := true}) [reorder_effect] using args.alignedLink
    · simpa (config := {decide := true}) [fieldRead, reorder_memory, reorder_effect] using inverse
  have lowered : fieldRun .mul s =
      (Crypto.P256.PointLoad.RISCV64.fieldRun .mul (reordered s)).put 10 0 := by
    change Crypto.P256.ModAdd.RISCV64.execute
      (Crypto.Ed25519.ScalarMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core) s =
      (Crypto.P256.ModAdd.RISCV64.execute
        (Crypto.P256.ModMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core) (reordered s)).put 10 0
    rw [lift_execute, lift_execute]
    exact Crypto.Ed25519.ScalarMul.RISCV64.execute_eq s
  rw [lowered]
  simpa (config := {decide := true}) [reorder_effect] using mul_keeps (reordered s) inputs

theorem field_tag (op : FieldOp) (s : CPU) (args : Operands op s) : (fieldRun op s).reg 19 = s.reg 19 := by
  cases op with
  | mul => exact multiply_tag s args
  | add | sub => exact untouched _ _ _ (by decide +kernel)

end Crypto.Secp256k1.LiftX.RISCV64
