import Proofs.P256PointLoad.RISCVFieldImage
import Proofs.P256PointLoad.ARMField
import Proofs.P256ModMul.RISCVFrame
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.P256.PointLoad.RISCV64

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

def fieldRead (s : CPU) (r : Reg) : Words := readLimbs s.mem (s.reg r)

def fieldMemory (op : FieldOp) (s : CPU) : Memory :=
  match op with
  | .mul => savedMemory s
  | .add | .sub => s.mem

def coreCode : FieldOp → List Crypto.AES128CTR.RISCV64.Op
  | .mul => Crypto.P256.ModMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core
  | .add => Crypto.P256.ModAdd.RISCV64.code
  | .sub => Crypto.P256.ModSub.RISCV64.code

def fieldRun (op : FieldOp) (s : CPU) : CPU := Crypto.P256.ModAdd.RISCV64.execute (coreCode op) s

structure Operands (op : FieldOp) (s : CPU) : Prop where
  left : (fieldRead s 11).value < (fieldRead s 13).value
  right : (fieldRead s 12).value < (fieldRead s 13).value
  alignedLink : (s.reg 1).toNat % 2 = 0
  multiply : op = .mul → Footprints s ∧
    Crypto.P256.ModMul.Modulus (fieldRead s 13).value (s.mem.read64 (s.reg 13 + 32#64)).toNat

structure FieldEffect (op : FieldOp) (s out : CPU) (words : Words) : Prop where
  memory : out.mem = writeLimbs (fieldMemory op s) (s.reg 10) words
  value : words.value = fieldValue op (fieldRead s 13).value (fieldRead s 11).value (fieldRead s 12).value
  pc : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  output : out.reg 9 = s.reg 9
  input : out.reg 18 = s.reg 18
  pool : out.reg 27 = s.reg 27

private theorem lift_execute (ops : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change Crypto.P256.ModAdd.RISCV64.execute (tail.map Crypto.AES128CTR.RISCV64.Op.core) (op.step s) =
      execute tail (op.step s)
    exact ih _

private theorem initial_values (s : CPU) (regions : Footprints s) :
    initialModulus s = (fieldRead s 13).value ∧
      initialLeft s = (fieldRead s 11).value ∧
      initialRight s = (fieldRead s 12).value ∧ initialInverse s = (s.mem.read64 (s.reg 13 + 32#64)).toNat := by
  have m := load_limbs_outside s regions.stack (constantRegion s) regions.constants regions.constantsSeparate (by change 32 ≤ 40; decide)
  have a := load_limbs_outside s regions.stack (leftRegion s) regions.left regions.leftSeparate (by change 32 ≤ 32; decide)
  have b := load_limbs_outside s regions.stack (rightRegion s) regions.right regions.rightSeparate (by change 32 ≤ 32; decide)
  have inv := read_outside_stack s regions.stack (constantRegion s) regions.constants regions.constantsSeparate 32 (by change 32 + 8 ≤ 40; decide)
  exact ⟨congrArg Words.value m, congrArg Words.value a, congrArg Words.value b, congrArg BitVec.toNat inv⟩

private theorem decode_limbs (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem untouched (op : FieldOp) (s : CPU) (r : Reg)
    (test : (coreCode op).all (fun i => !(i.registerTarget == some r)) = true) : (fieldRun op s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro instruction member touches
  have known := List.all_eq_true.mp test instruction member
  simp [touches] at known

private theorem multiply_effect (s : CPU) (args : Operands .mul s) :
    ∃ words, FieldEffect .mul s (fieldRun .mul s) words := by
  obtain ⟨regions, modulus⟩ := args.multiply rfl
  obtain ⟨m, a, b, inverse⟩ := initial_values s regions
  have inputs : Crypto.P256.ModMul.RISCV64.Inputs s := by
    constructor
    · rw [m, inverse]
      exact modulus
    · rw [m, b]
      exact args.right
  obtain ⟨words, out⟩ := Crypto.P256.ModMul.RISCV64.computed_output s inputs
  have output := Crypto.P256.ModMul.RISCV64.restore_saved s _ words regions out (9, 1) (by decide +kernel)
  have input := Crypto.P256.ModMul.RISCV64.restore_saved s _ words regions out (18, 2) (by decide +kernel)
  have pool := untouched .mul s 27 (by decide +kernel)
  have lowered : fieldRun .mul s = execute Crypto.P256.ModMul.RISCV64.program s := lift_execute _ s
  refine ⟨words, ?_⟩
  refine ⟨?memory, ?value, ?pc, ?stack, ?output, ?input, pool⟩
  case memory =>
    rw [lowered]
    exact out.memory
  case pc =>
    rw [lowered]
    exact out.pc.trans (align_link _ args.alignedLink)
  case stack =>
    rw [lowered]
    exact out.stack
  case output =>
    rw [lowered]
    exact output
  case input =>
    rw [lowered]
    exact input
  case value =>
    have enc := out.functional
    rw [Crypto.P256.ModMul.referenceBytes, m, a, b, decode_limbs, decode_limbs, decode_limbs] at enc
    let modulusValue := (fieldRead s 13).value
    let lhsValue := (fieldRead s 11).value
    let rhsValue := (fieldRead s 12).value
    let product : Int := (lhsValue : Int) * (rhsValue : Int) * Crypto.P256.ModMul.radix.gcdA modulusValue
    have positive : 0 < modulusValue := Nat.zero_lt_of_lt args.left
    have positiveInt : 0 < (modulusValue : Int) := by exact_mod_cast positive
    have productBound : Crypto.P256.ModMul.referenceValue modulusValue lhsValue rhsValue < modulusValue := by
      unfold Crypto.P256.ModMul.referenceValue
      apply Int.ofNat_lt.mp
      rw [Int.toNat_of_nonneg (Int.emod_nonneg product (ne_of_gt positiveInt))]
      exact Int.emod_lt_of_pos product positiveInt
    have value := congrArg ofLE enc
    rw [decode_limbs, EthLib.Base.ByteOrder.ofLE_toLE] at value
    change words.value = Crypto.P256.ModMul.referenceValue modulusValue lhsValue rhsValue % 256 ^ 32 at value
    have bounded : Crypto.P256.ModMul.referenceValue modulusValue lhsValue rhsValue < 256 ^ 32 :=
      productBound.trans (fieldRead s 13).value_lt
    exact value.trans (Nat.mod_eq_of_lt bounded)

theorem field_effect (op : FieldOp) (s : CPU) (args : Operands op s) :
    ∃ words, FieldEffect op s (fieldRun op s) words := by
  cases op with
  | mul => exact multiply_effect s args
  | add =>
    obtain ⟨memory, pc, stack⟩ := Crypto.P256.ModAdd.RISCV64.serial_effect s
    exact ⟨selectLimbs (fieldRead s 11) (fieldRead s 12) (fieldRead s 13),
      memory, selectLimbs_value _ _ _ args.left args.right, pc.trans (align_link _ args.alignedLink), stack,
      untouched .add s 9 (by decide +kernel), untouched .add s 18 (by decide +kernel),
      untouched .add s 27 (by decide +kernel)⟩
  | sub =>
    obtain ⟨memory, pc, stack⟩ := Crypto.P256.ModSub.RISCV64.serial_effect s
    exact ⟨subtractResidues (fieldRead s 11) (fieldRead s 12) (fieldRead s 13),
      memory, subtractResidues_value _ _ _ args.left args.right, pc.trans (align_link _ args.alignedLink), stack,
      untouched .sub s 9 (by decide +kernel), untouched .sub s 18 (by decide +kernel),
      untouched .sub s 27 (by decide +kernel)⟩

end Crypto.P256.PointLoad.RISCV64
