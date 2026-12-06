import Proofs.Ed25519FePow.ARM64Branch
import Proofs.Ed25519PublicKey.ARM64PowerReference

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (FieldAccess fieldAt fieldOperations field_result latch_frame linkedBranch)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert (ProductChain)
open Crypto.X25519.Mul (RepresentsProduct)
open EthLib.Base.ByteOrder (ofLE)

abbrev Word := BitVec 64

def powerAccumulator (s : Arm64.State) := fieldAt s (s.sp + 32#64)

def squareEntry (s : Arm64.State) :=
  linkedBranch (runDecoded powerSquareArgs s) (BitVec.ofNat 64 multiplierOffset - 84#64)

def squared (s : Arm64.State) := runDecoded (fieldOperations .mul) (squareEntry s)

def productEntry (s : Arm64.State) :=
  linkedBranch (runDecoded powerProductArgs (powerChosen (squared s)))
    (BitVec.ofNat 64 multiplierOffset - 116#64)

def multiplied (s : Arm64.State) := runDecoded (fieldOperations .mul) (productEntry s)

def selected (base : Word) (s : Arm64.State) :=
  if (powerChosen (squared s)).pc = base + 104#64 then multiplied s else powerChosen (squared s)

def powerRound (base : Word) (s : Arm64.State) := runDecoded powerLatch (selected base s)

def powerLoop (base : Word) (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => powerRound base (powerLoop base s n)

theorem probe_keeps_stack (s : Arm64.State) :
    (powerChosen s).sp = s.sp := by
  have loaded : (powerLoaded s).sp = s.sp := by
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
  exact chosen.trans (shifted.trans loaded)

structure SquareInputs (s : Arm64.State) : Prop where
  ready : FieldAccess .mul (squareEntry s)
  left : fieldAt (squareEntry s) ((squareEntry s).readReg64 .x1) = powerAccumulator s
  right : fieldAt (squareEntry s) ((squareEntry s).readReg64 .x2) = powerAccumulator s
  output : fieldAt (squared s) ((squareEntry s).readReg64 .x0) = powerAccumulator (squared s)

structure ProductInputs (s : Arm64.State) (input : FieldElement) : Prop where
  ready : FieldAccess .mul (productEntry s)
  left : fieldAt (productEntry s) ((productEntry s).readReg64 .x1) = powerAccumulator (squared s)
  right : fieldAt (productEntry s) ((productEntry s).readReg64 .x2) = input
  output : fieldAt (multiplied s) ((productEntry s).readReg64 .x0) = powerAccumulator (multiplied s)

structure RoundInputs (base : Word) (s : Arm64.State) (input : FieldElement) (e : Nat) : Prop where
  initial : ofLE (powerAccumulator s) = 1
  square : ∀ n < 255, SquareInputs (powerLoop base s n)
  probePC : ∀ n < 255, (squared (powerLoop base s n)).pc = base + 88#64
  probe : ∀ (n : Nat) (range : n < 255), ProbeInput ⟨254 - n, by omega⟩ e (squared (powerLoop base s n))
  product : ∀ n < 255, e.testBit (254 - n) = true → ProductInputs (powerLoop base s n) input

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem loop_reference (base : Word) (s : Arm64.State) (input : FieldElement) (e : Nat)
    (inputs : RoundInputs base s input e) (n : Nat) (bound : n ≤ 255) :
    ProductChain input n (exponentPrefix e n) (powerAccumulator (powerLoop base s n)) := by
  induction n with
  | zero => exact .initial inputs.initial
  | succ n ih =>
    let mid := powerLoop base s n
    have range : n < 255 := by omega
    have old := ih (by omega)
    rw [exponentPrefix_parent e n range] at old
    have square := inputs.square n range
    have squareResult := (field_result .mul (squareEntry mid) square.ready).value
    change RepresentsProduct (fieldAt (squareEntry mid) ((squareEntry mid).readReg64 .x1))
      (fieldAt (squareEntry mid) ((squareEntry mid).readReg64 .x2))
      (fieldAt (squared mid) ((squareEntry mid).readReg64 .x0)) at squareResult
    rw [square.left, square.right, square.output] at squareResult
    have ready := inputs.probe n range
    have probe := power_chosen (squared mid) ⟨254 - n, by omega⟩ e ready
    have branch : (powerChosen (squared mid)).pc = base + 104#64 ↔ e.testBit (254 - n) = true := by
      rw [probe.1, inputs.probePC n range]
      cases e.testBit (254 - n) <;> simp [BitVec.add_assoc]
    have latch : (runDecoded powerLatch (selected base mid)).mem = (selected base mid).mem ∧
        (runDecoded powerLatch (selected base mid)).sp = (selected base mid).sp :=
      latch_frame (selected base mid)
    change ProductChain input (n + 1) (exponentPrefix e (n + 1))
      (powerAccumulator (runDecoded powerLatch (selected base mid)))
    have kept : powerAccumulator (runDecoded powerLatch (selected base mid)) = powerAccumulator (selected base mid) := by
      simp only [powerAccumulator, fieldAt, latch.1, latch.2]
    rw [kept]
    by_cases odd : exponentPrefix e (n + 1) % 2 = 1
    · have bit : e.testBit (254 - n) = true := by simp [exponentPrefix_bit, odd]
      have product := inputs.product n range bit
      have result := (field_result .mul (productEntry mid) product.ready).value
      change RepresentsProduct (fieldAt (productEntry mid) ((productEntry mid).readReg64 .x1))
        (fieldAt (productEntry mid) ((productEntry mid).readReg64 .x2))
        (fieldAt (multiplied mid) ((productEntry mid).readReg64 .x0)) at result
      rw [product.left, product.right, product.output] at result
      rw [selected, if_pos (branch.mpr bit)]
      exact .squareMultiply old odd squareResult result
    · have bit : e.testBit (254 - n) = false := by simp [exponentPrefix_bit, odd]
      have same : powerAccumulator (powerChosen (squared mid)) = powerAccumulator (squared mid) := by
        simp only [powerAccumulator, fieldAt, probe.2, probe_keeps_stack (squared mid)]
      have skipped : (powerChosen (squared mid)).pc ≠ base + 104#64 := by
        intro taken
        have contradiction := branch.mp taken
        simp [bit] at contradiction
      rw [selected, if_neg skipped, same]
      exact .square old (by omega) squareResult

theorem full_result (base : Word) (s : Arm64.State) (input publicExponent : FieldElement)
    (fits : ofLE publicExponent < 2 ^ 255) (ready : RoundInputs base s input (ofLE publicExponent)) :
    RepresentsPower input publicExponent (powerAccumulator (powerLoop base s 255)) := by
  have result := loop_reference base s input (ofLE publicExponent) ready 255 (by decide)
  rw [(short_prefixes _).1] at result
  exact chain_matches fits result

end Crypto.Ed25519.FePow.ARM64
