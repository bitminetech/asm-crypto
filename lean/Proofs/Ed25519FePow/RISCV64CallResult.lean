import Proofs.Ed25519FePow.RISCV64Boundary
import Proofs.Ed25519FePow.ExponentWords
import Proofs.Ed25519PublicKey.RISCV64PowerInputCopy

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.PublicKey.RISCV64
  (PowerOutputAccess fieldAt powerAccumulator powerAccumulatorSet_keepsBase powerBase powerLoop
    powerSetAccumulator snapshotBase snapshotCode snapshot_effect_bounded snapshotWord)
open Crypto.Poly1305.RISCV64
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open EthLib.Base.ByteOrder (ofLE)

structure InputApart (s : CPU) : Prop where
  saved : ∀ i : Fin 32, 104 ≤ (s.reg 10#5 + BitVec.ofNat 64 i.val - savedBase s).toNat
  locals : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    ((powerSnapshotStart s).reg 10#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      snapshotBase (powerSnapshotStart s) 0).toNat

private theorem arguments_memory (s : CPU) : (execute powerArguments s).mem = s.mem := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem source_word (s : CPU) (separate : InputApart s) (i : Fin 4) :
    snapshotWord (powerSnapshotStart s) 10#5 i.val = s.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) := by
  have inSaved : (powerSaved s).reg 10#5 = s.reg 10#5 := by
    unfold powerSaved CPU.reg
    rw [(caller_enter_execution s 64).1]
    change (s.put 2#5 (reservedStack s 64)).reg 10#5 = _
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  have pointer : (powerSnapshotStart s).reg 10#5 = s.reg 10#5 := (execute_keeps_register powerArguments (powerSaved s) 10#5 (by decide +kernel)).trans inSaved
  have saved : (powerSnapshotStart s).mem = (powerSaved s).mem := arguments_memory (powerSaved s)
  unfold snapshotWord
  rw [show (powerSnapshotStart s).reg 10#5 = _ from pointer, saved, powerSaved, (caller_enter_execution s 64).2.2]
  apply read64_eq_of_cells
  intro j
  have away := separate.saved ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at away
  exact writeWords_outside _ _ _ 13 _ away

set_option maxRecDepth 8192 in
theorem setup_from_caller (s : CPU) (apart : InputApart s) :
    powerBase (powerEntered s) = fieldAt s (s.reg 10#5) := by
  let before := powerSnapshotStart s
  let copied := execute (snapshotCode 10#5 0 4) before
  rw [setup_shape, powerAccumulatorSet_keepsBase]
  have copy := snapshot_effect_bounded before 10#5 (by decide) 0 4 apart.locals
  have sp : copied.reg 2#5 = before.reg 2#5 := copy.preserved 2#5 (by decide)
  have word (i : Fin 4) : copied.mem.read64 (before.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) := by
    have base : snapshotBase before 0 = before.reg 2#5 := by simp [snapshotBase]
    rw [copy.memory, ← base]
    exact (writeWords_word _ _ _ 4 i.val i.isLt (by decide)).trans (source_word s apart i)
  have a : copied.mem.read64 (before.reg 2#5) = s.mem.read64 (s.reg 10#5) := by
    simpa using word 0
  have b : copied.mem.read64 (before.reg 2#5 + 8) = s.mem.read64 (s.reg 10#5 + 8) := word 1
  have c : copied.mem.read64 (before.reg 2#5 + 16) = s.mem.read64 (s.reg 10#5 + 16) := word 2
  have d : copied.mem.read64 (before.reg 2#5 + 24) = s.mem.read64 (s.reg 10#5 + 24) := word 3
  change fieldAt copied (copied.reg 2#5) = fieldAt s (s.reg 10#5)
  unfold fieldAt memoryWords
  rw [sp, a, b, c, d]

theorem exponent_read (s : CPU) (p : Addr) (i : Fin 4) :
    s.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) = exponentWord (ofLE (fieldAt s p)) i.val := by
  unfold fieldAt
  rw [exponent_word_eq]
  obtain ⟨i, bound⟩ := i
  interval_cases i <;> simp [exponentLimb, memoryWords]

theorem returned_reference (s : CPU) (fits : ofLE (fieldAt s (s.reg 11#5)) < 2 ^ 255)
    (rounds : RoundInputs (powerEntered s) (fieldAt s (s.reg 10#5)) (ofLE (fieldAt s (s.reg 11#5))))
    (copy : PowerOutputAccess (powerComputed s))
    (destination : (powerComputed s).reg 8#5 = s.reg 12#5) :
    RepresentsPower (fieldAt s (s.reg 10#5)) (fieldAt s (s.reg 11#5))
      (fieldAt (powerReturned (powerComputed s)) (s.reg 12#5)) ∧
      (powerReturned (powerComputed s)).reg 10#5 = 0#64 := by
  have math := full_result (powerEntered s) _ _ fits rounds
  have result := return_value (powerComputed s) copy
  refine ⟨?_, result.2⟩
  rw [← destination, result.1]
  exact math

end Crypto.Ed25519.FePow.RISCV64
