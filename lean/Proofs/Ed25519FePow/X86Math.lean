import Proofs.Ed25519FePow.X86Branch
import Proofs.Ed25519PublicKey.X86PowerReference

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Ed25519.PublicKey.X86_64
  (FieldPlacement ProductBindings SquareBindings fieldAt fieldMul_result fieldOperations powerAccumulator
    powerBeforeLatch powerLatchCode powerLimbAddress powerProductEntry powerProducted powerProbed powerRound
    powerSquareEntry powerSquared power_latch_keeps_accumulator takesProduct)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert (ProductChain)
open Crypto.X25519.Mul (RepresentsProduct)
open EthLib.Base.ByteOrder (ofLE)

def powerLoop (base : Val) (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => powerRound base (powerLoop base s n)

structure ProbeInputs (base : Val) (s : Cpu) (index : Fin 255) (e : Nat) : Prop where
  pc : (powerSquared s).rip = base + 116#64
  live : (powerSquared s).ms = none
  counter : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 index.val
  table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) index.val) =
    exponentWord e (index.val / 64)
  target : canonical (base + 156#64) = true

structure RoundInputs (base : Val) (authority : Authority) (s : Cpu) (input : FieldElement) (e : Nat) : Prop where
  initial : ofLE (powerAccumulator s) = 1
  squarePlace : ∀ n < 255, FieldPlacement .mul (base + 368#64) authority (powerSquareEntry (powerLoop base s n))
  square : ∀ n < 255, SquareBindings (powerLoop base s n)
  probe : ∀ (n : Nat) (bound : n < 255), ProbeInputs base (powerLoop base s n) ⟨254 - n, by omega⟩ e
  skipped : ∀ n < 255, powerAccumulator (powerProbed (powerLoop base s n)) =
    powerAccumulator (powerSquared (powerLoop base s n))
  productPlace : ∀ n < 255, e.testBit (254 - n) = true →
    FieldPlacement .mul (base + 368#64) authority (powerProductEntry (powerLoop base s n))
  product : ∀ n < 255, e.testBit (254 - n) = true → ProductBindings (powerLoop base s n) input
  latch : ∀ n < 255, let before := powerBeforeLatch base (powerLoop base s n)
    before.ms = none ∧ canonical (before.rip - 60#64) = true

attribute [local irreducible] powerSquared powerProducted run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem loop_reference (base : Val) (authority : Authority) (s : Cpu) (input : FieldElement) (e : Nat)
    (inputs : RoundInputs base authority s input e) (n : Nat) (bound : n ≤ 255) :
    ProductChain input n (exponentPrefix e n) (powerAccumulator (powerLoop base s n)) := by
  induction n with
  | zero => exact .initial inputs.initial
  | succ n ih =>
    let mid := powerLoop base s n
    have range : n < 255 := by omega
    have old := ih (by omega)
    rw [exponentPrefix_parent e n range] at old
    have square := inputs.square n range
    have squareResult := (fieldMul_result (inputs.squarePlace n range)).reference
    rw [show Crypto.ChaCha20.X86_64.execute (fieldOperations .mul) (powerSquareEntry mid) = powerSquared mid by
      unfold powerSquared; rfl] at squareResult
    change RepresentsProduct (fieldAt (powerSquareEntry mid) ((powerSquareEntry mid).regs.get .rsi))
      (fieldAt (powerSquareEntry mid) ((powerSquareEntry mid).regs.get .rdx))
      (fieldAt (powerSquared mid) ((powerSquareEntry mid).regs.get .rdi)) at squareResult
    rw [square.x, square.y, square.dst] at squareResult
    let index : Fin 255 := ⟨254 - n, by omega⟩
    have ready := inputs.probe n range
    have choice := power_probe base mid index e ready.pc ready.live ready.counter ready.table ready.target
    have branch : takesProduct base mid ↔ e.testBit (254 - n) = true := by
      change (powerProbed mid).rip = base + 138#64 ↔ e.testBit (254 - n) = true
      rw [choice.1]
      cases e.testBit (254 - n) <;> simp
    have latch := inputs.latch n range
    change ProductChain input (n + 1) (exponentPrefix e (n + 1))
      (powerAccumulator (run powerLatchCode (powerBeforeLatch base mid)))
    rw [power_latch_keeps_accumulator _ latch.1 latch.2]
    by_cases odd : exponentPrefix e (n + 1) % 2 = 1
    · have bit : e.testBit (254 - n) = true := by simp [exponentPrefix_bit, odd]
      have product := inputs.product n range bit
      have result := (fieldMul_result (inputs.productPlace n range bit)).reference
      rw [show Crypto.ChaCha20.X86_64.execute (fieldOperations .mul) (powerProductEntry mid) = powerProducted mid by
        unfold powerProducted; rfl] at result
      change RepresentsProduct (fieldAt (powerProductEntry mid) ((powerProductEntry mid).regs.get .rsi))
        (fieldAt (powerProductEntry mid) ((powerProductEntry mid).regs.get .rdx))
        (fieldAt (powerProducted mid) ((powerProductEntry mid).regs.get .rdi)) at result
      rw [product.x, product.y, product.dst] at result
      rw [powerBeforeLatch, if_pos (branch.mpr bit)]
      exact .squareMultiply old odd squareResult result
    · have bit : e.testBit (254 - n) = false := by simp [exponentPrefix_bit, odd]
      have skipped : ¬takesProduct base mid := by
        intro taken
        have contradiction := branch.mp taken
        simp [bit] at contradiction
      rw [powerBeforeLatch, if_neg skipped, inputs.skipped n range]
      exact .square old (by omega) squareResult

theorem full_result (base : Val) (authority : Authority) (s : Cpu) (input publicExponent : FieldElement)
    (fits : ofLE publicExponent < 2 ^ 255) (ready : RoundInputs base authority s input (ofLE publicExponent)) :
    RepresentsPower input publicExponent (powerAccumulator (powerLoop base s 255)) := by
  have result := loop_reference base authority s input (ofLE publicExponent) ready 255 (by decide)
  rw [(short_prefixes _).1] at result
  exact chain_matches fits result

end Crypto.Ed25519.FePow.X86_64
