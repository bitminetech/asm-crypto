import Proofs.P256PointLoad.RISCVFieldEffect
import Proofs.Ed25519ScalarMul.RISCV64Serial
import Proofs.Ed25519ScalarAdd.RISCVSerial
import Proofs.Secp256k1ModSub.RISCVEffects

namespace Crypto.Secp256k1.PointDouble.RISCV64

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

def fieldImage : FieldOp → List (Array UInt8)
  | .mul => Crypto.Ed25519.ScalarMulImage.RISCV64.instructions
  | .add => Crypto.Ed25519.ScalarAdd.RISCV64.instructions
  | .sub => Crypto.Secp256k1.ModSub.RISCV64.instructions

def fieldCode : FieldOp → List Crypto.AES128CTR.RISCV64.Op
  | .mul => Crypto.Ed25519.ScalarMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core
  | .add => Crypto.Ed25519.ScalarAdd.RISCV64.code
  | .sub => Crypto.Secp256k1.ModSub.RISCV64.code

theorem field_checked (op : FieldOp) :
    Crypto.P256.ModAdd.RISCV64.Linked.checkFragment (fieldImage op) 0 (fieldCode op) = true := by
  cases op <;> decide +kernel

theorem field_replay {base : Addr} {s : CPU} {op : FieldOp}
    (pc : s.pc = base) (image : loaded (fieldImage op) base s) (exec : CodeGrants (fieldImage op) base s)
    (data : Crypto.AES128CTR.RISCV64.DataGrants (fieldCode op) s) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay (fieldImage op) base s
      (Crypto.AES128CTR.RISCV64.observations (fieldCode op) s)
      (Crypto.P256.ModAdd.RISCV64.execute (fieldCode op) s) :=
  Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (field_checked op) (by simpa using pc) image exec data

def fieldRun (op : FieldOp) (s : CPU) : CPU := Crypto.P256.ModAdd.RISCV64.execute (fieldCode op) s

structure Operands (op : FieldOp) (s : CPU) : Prop where
  left : (fieldRead s 10).value < (fieldRead s 12).value
  right : (fieldRead s 11).value < (fieldRead s 12).value
  alignedLink : (s.reg 1).toNat % 2 = 0
  multiply : op = .mul → Footprints (reordered s) ∧
    Crypto.P256.ModMul.Modulus (fieldRead s 12).value (s.mem.read64 (s.reg 12 + 32#64)).toNat

structure FieldEffect (op : FieldOp) (s out : CPU) (words : Words) : Prop where
  memory : out.mem = writeLimbs (fieldMemory op s) (s.reg 13) words
  value : words.value = fieldValue op (fieldRead s 12).value (fieldRead s 10).value (fieldRead s 11).value
  pc : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  output : out.reg 9 = s.reg 9
  input : out.reg 18 = s.reg 18
  pool : out.reg 27 = s.reg 27

  success : out.reg 10 = 0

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

private theorem transfer (s t : CPU) (words : Words)
    (h : Crypto.P256.PointLoad.RISCV64.FieldEffect .mul (reordered s) t words) :
    FieldEffect .mul s (t.put 10 0) words := by
  have saved : savedMemory (reordered s) = savedMemory s := by
    simp (config := {decide := true}) [savedMemory, Crypto.P256.ModMul.RISCV64.saveRegs,
      Crypto.P256.ModMul.RISCV64.savedStack, reorder_effect, reorder_memory]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa (config := {decide := true}) [fieldMemory, saved, reorder_effect] using h.memory
  · simpa (config := {decide := true}) [fieldRead, reorder_effect, reorder_memory] using h.value
  · simpa (config := {decide := true}) [reorder_effect] using h.pc
  · simpa (config := {decide := true}) [reorder_effect] using h.stack
  · simpa (config := {decide := true}) [reorder_effect] using h.output
  · simpa (config := {decide := true}) [reorder_effect] using h.input
  · simpa (config := {decide := true}) [reorder_effect] using h.pool
  · simp

private theorem multiply_effect (s : CPU) (args : Operands .mul s) :
    ∃ words, FieldEffect .mul s (fieldRun .mul s) words := by
  obtain ⟨footprint, inverse⟩ := args.multiply rfl
  have inputs : Crypto.P256.PointLoad.RISCV64.Operands .mul (reordered s) := by
    refine ⟨?_, ?_, ?_, fun _ => ⟨footprint, ?_⟩⟩
    · simpa (config := {decide := true}) [fieldRead, reorder_memory, reorder_effect] using args.left
    · simpa (config := {decide := true}) [fieldRead, reorder_memory, reorder_effect] using args.right
    · simpa (config := {decide := true}) [reorder_effect] using args.alignedLink
    · simpa (config := {decide := true}) [fieldRead, reorder_memory, reorder_effect] using inverse
  obtain ⟨words, h⟩ := Crypto.P256.PointLoad.RISCV64.field_effect .mul (reordered s) inputs
  have lowered : fieldRun .mul s =
      (Crypto.P256.PointLoad.RISCV64.fieldRun .mul (reordered s)).put 10 0 := by
    change Crypto.P256.ModAdd.RISCV64.execute
      (Crypto.Ed25519.ScalarMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core) s =
      (Crypto.P256.ModAdd.RISCV64.execute
        (Crypto.P256.ModMul.RISCV64.program.map Crypto.AES128CTR.RISCV64.Op.core) (reordered s)).put 10 0
    rw [lift_execute, lift_execute]
    exact Crypto.Ed25519.ScalarMul.RISCV64.execute_eq s
  rw [lowered]
  exact ⟨words, transfer s _ _ h⟩

theorem field_effect (op : FieldOp) (s : CPU) (args : Operands op s) :
    ∃ words, FieldEffect op s (fieldRun op s) words := by
  cases op with
  | mul => exact multiply_effect s args
  | add =>
    obtain ⟨memory, pc, stack, success⟩ := Crypto.Ed25519.ScalarAdd.RISCV64.serial_effect s
    exact ⟨selectLimbs (fieldRead s 10) (fieldRead s 11) (fieldRead s 12),
      memory, selectLimbs_value _ _ _ args.left args.right, pc.trans (align_link _ args.alignedLink), stack,
      untouched .add s 9 (by decide +kernel), untouched .add s 18 (by decide +kernel),
      untouched .add s 27 (by decide +kernel), success⟩
  | sub =>
    obtain ⟨memory, pc, stack, success⟩ := Crypto.Secp256k1.ModSub.RISCV64.serial_effect s
    exact ⟨subtractResidues (fieldRead s 10) (fieldRead s 11) (fieldRead s 12),
      memory, subtractResidues_value _ _ _ args.left args.right, pc.trans (align_link _ args.alignedLink), stack,
      untouched .sub s 9 (by decide +kernel), untouched .sub s 18 (by decide +kernel),
      untouched .sub s 27 (by decide +kernel), success⟩

end Crypto.Secp256k1.PointDouble.RISCV64
