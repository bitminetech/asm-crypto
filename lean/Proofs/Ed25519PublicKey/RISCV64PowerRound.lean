import Proofs.Ed25519PublicKey.RISCV64PowerLoopSail
import Proofs.Ed25519PublicKey.RISCV64PointFieldResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Mul (RepresentsProduct)

def powerAccumulator (s : CPU) : FieldElement := fieldAt s (s.reg 2#5 + 32#64)
def powerBase (s : CPU) : FieldElement := fieldAt s (s.reg 2#5)

private theorem field_same (s out : CPU) (mem : out.mem = s.mem) (p : Addr) : fieldAt out p = fieldAt s p :=
  fieldAt_agrees s out p (fun j => congrArg (fun m : Arm64.Memory => m.cells (p + BitVec.ofNat 64 j.val)) mem)

structure PowerArguments (s called : CPU) (square : Bool) : Prop where
  accumulator : called.reg 10#5 = s.reg 2#5 + 32#64
  left : called.reg 11#5 = s.reg 2#5 + 32#64
  right : called.reg 12#5 = s.reg 2#5 + (if square then 32#64 else 0#64)
  stack : called.reg 2#5 = s.reg 2#5
  memory : called.mem = s.mem

theorem squareArgs (s : CPU) : PowerArguments s (powerSquareEntry s) true := by
  constructor <;>
    simp (config := {decide := true}) [powerSquareEntry, squareCall, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

theorem productArgs (s : CPU) : PowerArguments s (powerProductEntry s) false := by
  constructor <;>
    simp (config := {decide := true}) [powerProductEntry, productCall, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

structure PowerProductResult (s out : CPU) (square : Bool) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  value : RepresentsProduct (powerAccumulator s) (if square then powerAccumulator s else powerBase s)
    (powerAccumulator out)

set_option maxRecDepth 8192 in
private theorem callProduct (s called : CPU) (square : Bool) (args : PowerArguments s called square)
    (even : (called.reg 1#5).toNat % 2 = 0) :
    PowerProductResult s (execute FieldOperation.mul.program called) square := by
  let out := execute FieldOperation.mul.program called
  have ref := field_result .mul called even
  have stack : out.reg 2#5 = s.reg 2#5 := (ref.registers _ (.inl rfl)).trans args.stack
  have value : RepresentsProduct (fieldAt called (called.reg 11#5)) (fieldAt called (called.reg 12#5))
      (fieldAt out (called.reg 10#5)) := ref.value
  rw [args.left, args.right, args.accumulator, field_same s called args.memory, field_same s called args.memory] at value
  refine ⟨stack, ?_⟩
  unfold powerAccumulator powerBase
  rw [stack]
  cases square <;> simpa only [if_true, Bool.false_eq_true, if_false, BitVec.add_zero] using value

theorem powerSquare_product (s : CPU) (even : ((powerSquareEntry s).reg 1#5).toNat % 2 = 0) :
    PowerProductResult s (powerSquared s) true := callProduct s _ true (squareArgs s) even

theorem powerMul_product (s : CPU) (even : ((powerProductEntry s).reg 1#5).toNat % 2 = 0) :
    PowerProductResult s (powerProduct s) false := callProduct s _ false (productArgs s) even

structure PowerRoundGeometry (s : CPU) where
  squareEven : ((powerSquareEntry s).reg 1#5).toNat % 2 = 0
  productEven : exponentBit (powerSquared s) = true → ((powerProductEntry (powerProbeResult s)).reg 1#5).toNat % 2 = 0
  index : Fin 255
  indexReg : (powerSelected s).reg 9#5 = BitVec.ofNat 64 index.val

structure PowerRoundResult (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  even : exponentBit (powerSquared s) = false → RepresentsProduct (powerAccumulator s) (powerAccumulator s) (powerAccumulator out)
  odd : exponentBit (powerSquared s) = true →
    RepresentsProduct (powerAccumulator s) (powerAccumulator s) (powerAccumulator (powerSquared s)) ∧
      RepresentsProduct (powerAccumulator (powerSquared s)) (powerBase (powerProbeResult s)) (powerAccumulator out)

private theorem probe_accumulator (s : CPU) : powerAccumulator (exponentProbe s) = powerAccumulator s := by
  have view := exponentProbe_effect s
  unfold powerAccumulator
  rw [view.stack]
  exact field_same s _ view.memory _

private theorem latch_accumulator (s : CPU) (i : Fin 255) (index : s.reg 9#5 = BitVec.ofNat 64 i.val) :
    powerAccumulator (exponentAdvance s) = powerAccumulator s := by
  have view := exponentAdvance_effect s i index
  unfold powerAccumulator
  rw [view.2.2.2]
  exact field_same s _ view.2.2.1 _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerIteration_products (s : CPU) (inv : PowerRoundGeometry s) :
    PowerRoundResult s (powerIteration s) := by
  let squared := powerSquared s
  let probe := powerProbeResult s
  let selected := powerSelected s
  have square := powerSquare_product s inv.squareEven
  have carried : powerAccumulator probe = powerAccumulator squared := probe_accumulator squared
  have after := exponentAdvance_effect selected inv.index inv.indexReg
  have value : powerAccumulator (powerIteration s) = powerAccumulator selected :=
    latch_accumulator selected inv.index inv.indexReg
  have oldStack : probe.reg 2#5 = s.reg 2#5 := (exponentProbe_effect squared).stack.trans square.stack
  have squareValue : RepresentsProduct (powerAccumulator s) (powerAccumulator s) (powerAccumulator squared) := square.value
  refine ⟨after.2.2.2.trans ?_, ?_, ?_⟩
  · by_cases bit : exponentBit squared = true
    · change (if exponentBit squared then powerProduct probe else probe).reg 2#5 = _
      rw [if_pos bit]
      exact (powerMul_product _ (inv.productEven bit)).stack.trans oldStack
    · change (if exponentBit squared then powerProduct probe else probe).reg 2#5 = _
      rw [if_neg bit]
      exact oldStack
  · intro bit
    rw [value, show selected = probe by simp [selected, powerSelected, probe, bit], carried]
    exact squareValue
  · intro bit
    refine ⟨squareValue, ?_⟩
    rw [value, show selected = powerProduct probe by simp [selected, powerSelected, probe, bit], ← carried]
    exact (powerMul_product probe (inv.productEven bit)).value

end Crypto.Ed25519.PublicKey.RISCV64
