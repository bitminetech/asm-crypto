import Proofs.Ed25519FePow.ARM64Branch
import Proofs.Ed25519FePow.ARM64Child
import Proofs.Ed25519FePow.ARM64SquareCopy

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.X25519.Mul.ARM64 (scratch)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Base.ByteOrder (ofLE toLE)

def fieldAt (s : State) (p : Word) : FieldElement := (readWords s.mem p).bytes
def accumulator (s : State) : FieldElement := fieldAt s (s.sp + 32#64)
def input (s : State) : FieldElement := fieldAt s s.sp

def afterProbe (s : State) := powerChosen (mulOutput true s)

def joined (base : Word) (s : State) :=
  if (afterProbe s).pc = base + 104#64
  then runDecoded [.b 20#64] (mulOutput false (afterProbe s))
  else squareCopy (afterProbe s)

def round (base : Word) (s : State) := runDecoded powerLatch (joined base s)

def iterate (base : Word) (s : State) : Nat → State
  | 0 => s
  | n + 1 => round base (iterate base s n)

private theorem field_eq_of_cells (s t : State) (p : Word)
    (agree : ∀ i : Fin 32, s.mem.cells (p + BitVec.ofNat 64 i.val) =
      t.mem.cells (p + BitVec.ofNat 64 i.val)) :
    fieldAt s p = fieldAt t p := by
  have word (i : Fin 4) : s.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) =
      t.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine agree ⟨8 * i.val + j.val, ?_⟩
    have := i.isLt
    have := j.isLt
    omega
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  simp [fieldAt, readWords] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

private theorem probe_stack (s : State) : (powerChosen s).sp = s.sp := by
  have load : (powerLoaded s).sp = s.sp := by
    simp (config := {decide := true}) [powerLoaded, powerProbeLoad, powerProbe, runDecoded,
      execInstWithSvc, execBitfield, evalBitfield, execLdr, evalAddrMode,
      extendVal, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      State.readReg64, State.writeReg, State.writeReg64, State.readReg, State.advancePC,
      RegFile.read, RegFile.write, Memory.readSized, State.setStatus]
    split <;> rfl
  have shift : (powerShifted s).sp = (powerLoaded s).sp := by
    rw [powerShifted, Crypto.X25519.Invert.ARM64.shift_effect]
    rfl
  unfold powerChosen
  rw [skip_effect]
  split <;> exact shift.trans load

private theorem latch_frame (s : State) :
    (runDecoded powerLatch s).mem = s.mem ∧ (runDecoded powerLatch s).sp = s.sp := by
  let t := execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s
  change (if ConditionHolds .GE t.pstate then t.setPC (t.pc + (-72#64)) else t.advancePC).mem = _ ∧
    (if ConditionHolds .GE t.pstate then t.setPC (t.pc + (-72#64)) else t.advancePC).sp = _
  split <;> exact ⟨rfl, rfl⟩

private theorem delta (x y z : Word) : x + y - (x + z) = y - z := by bv_omega

private theorem child_keeps_input (square : Bool) (s : State) (grants : MulGrants square s) :
    input (mulOutput square s) = input s := by
  unfold input
  rw [(mulOutput_exact grants).2.1]
  apply field_eq_of_cells
  intro i
  apply mulOutput_outside grants
  · rw [delta]
    have bound := i.isLt
    cases square <;> interval_cases i.val <;> decide +kernel
  · unfold scratch
    have addBack (x y : Word) : x + y - (x - 64#64) = y + 64#64 := by bv_omega
    change 64 ≤ (s.sp + BitVec.ofNat 64 i.val - (s.sp - 64#64)).toNat
    rw [addBack]
    have bound := i.isLt
    interval_cases i.val <;> decide +kernel

private theorem copy_keeps_input (s : State) (access : CopyAccess s) :
    input (squareCopy s) = input s := by
  unfold input
  rw [(squareCopy_effect s access).2.1]
  apply field_eq_of_cells
  intro i
  apply squareCopy_outside s access
  rw [delta]
  have bound := i.isLt
  interval_cases i.val <;> decide +kernel

structure RoundValues (base : Word) (s : State) (index : Fin 255) (e : Nat) : Prop where
  square : MulGrants true s
  squareReturn : (mulOutput true s).pc = base + 88#64
  bit : ProbeInput index e (mulOutput true s)
  product : e.testBit index.val = true → MulGrants false (afterProbe s)
  copy : e.testBit index.val = false → CopyAccess (afterProbe s)

private theorem jump_fields (s : State) :
    accumulator (runDecoded [.b 20#64] s) = accumulator s ∧
    input (runDecoded [.b 20#64] s) = input s := ⟨rfl, rfl⟩

attribute [local irreducible] runDecoded mulOutput powerChosen

private theorem product_value (s : State) (ready : MulGrants false s) :
    accumulator (mulOutput false s) =
      Crypto.Ed25519.FeMul.reference (fieldAt s (s.sp + 64#64)) (input s) := by
  have product := mulOutput_exact ready
  unfold accumulator input fieldAt
  rw [product.2.1]
  have left : leftOffset false = 64#64 := rfl
  have right : rightOffset false = 0#64 := rfl
  have result : resultOffset false = 32#64 := rfl
  have bytes := product.1
  rw [left, right, result, BitVec.add_zero] at bytes
  exact bytes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem round_value {base : Word} {s : State} {index : Fin 255} {e : Nat}
    (ready : RoundValues base s index e) :
    accumulator (round base s) =
      (let squared := Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s)
       if e.testBit index.val then Crypto.Ed25519.FeMul.reference squared (input s) else squared) ∧
    input (round base s) = input s := by
  have square := mulOutput_exact ready.square
  have probed := power_chosen (mulOutput true s) index e ready.bit
  have probeSP : (afterProbe s).sp = (mulOutput true s).sp := probe_stack _
  have probeMem : (afterProbe s).mem = (mulOutput true s).mem := probed.2
  have postSquare : fieldAt (afterProbe s) ((afterProbe s).sp + 64#64) =
      Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s) := by
    simp only [fieldAt, probeSP, probeMem, square.2.1, accumulator]
    exact square.1
  have probeInput : input (afterProbe s) = input s := by
    have same : input (afterProbe s) = input (mulOutput true s) := by
      simp only [input, fieldAt, probeSP, probeMem]
    exact same.trans (child_keeps_input true s ready.square)
  have branch : (afterProbe s).pc = base + (if e.testBit index.val then 104#64 else 124#64) := by
    rw [show (afterProbe s).pc = _ from probed.1, ready.squareReturn]
    cases e.testBit index.val <;> simp [BitVec.add_assoc]
  have latch := latch_frame (joined base s)
  change accumulator (runDecoded powerLatch (joined base s)) = _ ∧
    input (runDecoded powerLatch (joined base s)) = _
  have latchAcc : accumulator (runDecoded powerLatch (joined base s)) = accumulator (joined base s) := by
    simp only [accumulator, fieldAt, latch.1, latch.2]
  have latchInput : input (runDecoded powerLatch (joined base s)) = input (joined base s) := by
    simp only [input, fieldAt, latch.1, latch.2]
  rw [latchAcc, latchInput]
  cases bit : e.testBit index.val
  · have skip : (afterProbe s).pc ≠ base + 104#64 := by
      rw [branch, bit]
      simp
    rw [joined, if_neg skip]
    refine ⟨?_, (copy_keeps_input _ (ready.copy bit)).trans probeInput⟩
    exact (congrArg (·.bytes) (squareCopy_exact _ (ready.copy bit))).trans postSquare
  · have taken : (afterProbe s).pc = base + 104#64 := by rw [branch, bit]; rfl
    rw [joined, if_pos taken]
    have value := product_value (afterProbe s) (ready.product bit)
    have jump := jump_fields (mulOutput false (afterProbe s))
    rw [jump.1, jump.2, value, postSquare, probeInput]
    exact ⟨rfl, (child_keeps_input false _ (ready.product bit)).trans probeInput⟩

theorem iterate_exact (base : Word) (s : State) (e : Nat)
    (init : accumulator s = toLE 32 1)
    (rounds : ∀ n (bound : n < 255),
      RoundValues base (iterate base s n) ⟨254 - n, by omega⟩ e)
    (n : Nat) (bound : n ≤ 255) :
    accumulator (iterate base s n) = foldedRounds (input s) n (exponentPrefix e n) ∧
    input (iterate base s n) = input s := by
  induction n with
  | zero => exact ⟨init, rfl⟩
  | succ n ih =>
    have cut : n < 255 := by omega
    obtain ⟨prev, data⟩ := ih (by omega)
    have step := round_value (rounds n cut)
    change accumulator (round base (iterate base s n)) = _ ∧
      input (round base (iterate base s n)) = _
    refine ⟨?_, step.2.trans data⟩
    rw [step.1, prev, data, foldedRounds, ← exponentPrefix_parent e n cut]
    simp only [exponentPrefix_bit, decide_eq_true_eq]

theorem iterate_rfc (base : Word) (s : State) (exponent : FieldElement)
    (fits : ofLE exponent < 2 ^ 255)
    (init : accumulator s = toLE 32 1)
    (rounds : ∀ n (bound : n < 255),
      RoundValues base (iterate base s n) ⟨254 - n, by omega⟩ (ofLE exponent)) :
    accumulator (iterate base s 255) = foldedReference (input s) exponent ∧
      RepresentsPower (input s) exponent (accumulator (iterate base s 255)) := by
  have exactResult := (iterate_exact base s (ofLE exponent) init rounds 255 (by decide)).1
  rw [(short_prefixes _).1] at exactResult
  exact ⟨exactResult, exactResult.symm ▸ foldedReference_rfc _ _ fits⟩

end Crypto.Ed25519.FePow.ARM64
