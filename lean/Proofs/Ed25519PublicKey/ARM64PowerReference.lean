import Proofs.Ed25519PublicKey.ARM64PowerExecution
import Proofs.Ed25519PublicKey.ARM64FieldResults
import Reference.X25519Invert

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.Invert (exponent ProductChain)
open EthLib.Base.ByteOrder (ofLE)

def powerAccumulator (s : Arm64.State) := fieldAt s (s.sp + 32#64)

structure SquareBindings (s : Arm64.State) : Prop where
  x : fieldAt (squareEntry s) ((squareEntry s).readReg64 .x1) = powerAccumulator s
  y : fieldAt (squareEntry s) ((squareEntry s).readReg64 .x2) = powerAccumulator s
  dst : (squareEntry s).readReg64 .x0 = (squared s).sp + 32#64

structure ProductBindings (s : Arm64.State) (original : FieldElement) : Prop where
  x : fieldAt (productEntry s) ((productEntry s).readReg64 .x1) = powerAccumulator (squared s)
  y : fieldAt (productEntry s) ((productEntry s).readReg64 .x2) = original
  dst : (productEntry s).readReg64 .x0 = (multiplied s).sp + 32#64

theorem latch_frame (s : Arm64.State) :
    (runDecoded powerLatch s).mem = s.mem ∧ (runDecoded powerLatch s).sp = s.sp := by
  let updated := ((s.writeReg64 .x20 (s.readReg64 .x20 - 1#64)).setPState
    (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC
  have subtract : runDecoded [.addSubImm .W64 .SUBS .x20 .x20 1#12 false] s = updated := by
    change ((s.writeReg64 .x20 (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC = _
    rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  have branches : runDecoded powerLatch s =
      runDecoded [.bCond .GE (-52#64)] (runDecoded [.addSubImm .W64 .SUBS .x20 .x20 1#12 false] s) := rfl
  rw [branches, subtract]
  change (if Arm64.ConditionHolds .GE updated.pstate then updated.setPC (updated.pc + (-52#64)) else updated.advancePC).mem = s.mem ∧
    (if Arm64.ConditionHolds .GE updated.pstate then updated.setPC (updated.pc + (-52#64)) else updated.advancePC).sp = s.sp
  by_cases taken : Arm64.ConditionHolds .GE updated.pstate = true
  · simp only [if_pos taken]
    exact ⟨rfl, rfl⟩
  · simp only [if_neg taken]
    exact ⟨rfl, rfl⟩

private theorem accumulator_latch (s : Arm64.State) : powerAccumulator (runDecoded powerLatch s) = powerAccumulator s := by
  simp only [powerAccumulator, fieldAt, (latch_frame s).1, (latch_frame s).2]

private theorem accumulator_probe (s : Arm64.State) (i : Fin 255) (ready : PowerProbeInput s i) :
    powerAccumulator (powerChosen s) = powerAccumulator s := by
  have loaded : (powerLoaded s).sp = s.sp := by
    -- The probe uses the exponent register, so the only possible fault is its load.
    simp (config := {decide := true}) [powerLoaded, powerProbeLoad, powerProbe, runDecoded,
      Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield, Arm64.execLdr, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.State.setStatus]
    split <;> rfl
  have shifted : (powerShifted s).sp = (powerLoaded s).sp := by
    rw [powerShifted, Crypto.X25519.Invert.ARM64.shift_effect]
    rfl
  have chosen : (powerChosen s).sp = (powerShifted s).sp := by
    rw [powerChosen, Crypto.X25519.Invert.ARM64.skip_effect]
    split <;> rfl
  simp only [powerAccumulator, fieldAt, chosen, shifted, loaded, (powerChosen_effect s i ready).2]

structure PowerMathPlacement (base : Word) (s : Arm64.State) (original : FieldElement) : Prop where
  initial : ofLE (powerAccumulator (powerEntered s)) = 1
  square : ∀ i : Fin 255, SquareBindings (powerPrefix base s i.val)
  product : ∀ i : Fin 255, exponent.testBit (exponentRound i).val = true →
    ProductBindings (powerPrefix base s i.val) original

private def exponentPrefix (i : Nat) := exponent / 2 ^ (255 - i)

private theorem exponentPrefix_parent (i : Nat) (bound : i < 255) : exponentPrefix i = exponentPrefix (i + 1) / 2 := by
  unfold exponentPrefix
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  congr 2
  omega

private theorem exponentPrefix_bit (i : Nat) : exponent.testBit (254 - i) = decide (exponentPrefix (i + 1) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold exponentPrefix
  have same : 255 - (i + 1) = 254 - i := by omega
  rw [same]

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerPrefix_reference (base : Word) (s : Arm64.State) (original : FieldElement)
    (place : PowerPlacement base s) (math : PowerMathPlacement base s original) (n : Nat) (bound : n ≤ 255) :
    ProductChain original n (exponentPrefix n) (powerAccumulator (powerPrefix base s n)) := by
  induction n with
  | zero => exact .initial math.initial
  | succ n ih =>
    let i : Fin 255 := ⟨n, by omega⟩
    let mid := powerPrefix base s n
    have ready := place.rounds i
    have square := math.square i
    have squaredResult := (field_result .mul (squareEntry mid) ready.square).value
    have same : RepresentsProduct (powerAccumulator mid) (powerAccumulator mid) (powerAccumulator (squared mid)) := by
      change RepresentsProduct (fieldAt (squareEntry mid) ((squareEntry mid).readReg64 .x1))
        (fieldAt (squareEntry mid) ((squareEntry mid).readReg64 .x2))
        (fieldAt (squared mid) ((squareEntry mid).readReg64 .x0)) at squaredResult
      rw [square.x, square.y, square.dst] at squaredResult
      exact squaredResult
    have converted := ih (by omega)
    rw [exponentPrefix_parent n (by omega)] at converted
    have next : powerAccumulator (powerPrefix base s (n+1)) = powerAccumulator (powerRoundSelected base mid) :=
      accumulator_latch (powerRoundSelected base mid)
    rw [next]
    have branch : (powerChosen (squared mid)).pc = base + 104#64 ↔ exponentPrefix (n + 1) % 2 = 1 := by
      rw [powerRound_takesProduct base mid (exponentRound i) ready]
      change exponent.testBit (254 - n) = true ↔ _
      rw [exponentPrefix_bit, decide_eq_true_eq]
    by_cases odd : exponentPrefix (n + 1) % 2 = 1
    · have taken := branch.mpr odd
      have observed : exponent.testBit (exponentRound i).val = true :=
        (powerRound_takesProduct base mid (exponentRound i) ready).mp taken
      have product := math.product i observed
      have leaf := (field_result .mul (productEntry mid) (ready.product taken).field).value
      have result : RepresentsProduct (powerAccumulator (squared mid)) original (powerAccumulator (multiplied mid)) := by
        change RepresentsProduct (fieldAt (productEntry mid) ((productEntry mid).readReg64 .x1))
          (fieldAt (productEntry mid) ((productEntry mid).readReg64 .x2))
          (fieldAt (multiplied mid) ((productEntry mid).readReg64 .x0)) at leaf
        rw [product.x, product.y, product.dst] at leaf
        exact leaf
      rw [powerRoundSelected, if_pos taken]
      exact .squareMultiply converted odd same result
    · have skipped := fun h => odd (branch.mp h)
      rw [powerRoundSelected, if_neg skipped, accumulator_probe _ _ ready.probe]
      exact .square converted (by omega) same

end Crypto.Ed25519.PublicKey.ARM64
