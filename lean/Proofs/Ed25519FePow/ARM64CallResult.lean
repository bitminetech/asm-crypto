import Proofs.Ed25519FePow.ARM64Bindings
import Proofs.Ed25519FePow.ARM64Boundary
import Proofs.Ed25519FePow.ExponentWords
import Proofs.Ed25519PublicKey.ARM64AddressGeometry
import Proofs.Ed25519PublicKey.ARM64SnapshotGrants

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64
  (PowerCopyAccess PowerSeedAccess SnapshotFrameGrant fieldAt fieldAt_agrees powerInput powerSeedSource subAligned)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside)
open EthLib.Base.ByteOrder (ofLE)

structure SetupAccess (s : Arm64.State) : Prop where
  save : SnapshotFrameGrant s
  stackFits : 160 ≤ s.sp.toNat
  source : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  locals : ∀ i : Fin 8, s.mem.canWrite (s.sp - 160#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  sourceApart : ∀ i : Fin 32, 96 ≤ (s.readReg64 .x0 + BitVec.ofNat 64 i.val - (s.sp - 96#64)).toNat

theorem seed_grants (s : Arm64.State) (access : SetupAccess s) : PowerSeedAccess (powerSaved s) true := by
  have frame := save_frame s access.save
  have saved := save_source s
  refine ⟨?_, ?_, ?_⟩
  · have aligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp access.save.aligned
    unfold Arm64.State.spAligned
    rw [frame.1]
    exact beq_iff_eq.mpr (subAligned s.sp 160 access.stackFits (by decide) aligned)
  · intro i
    rw [show powerSeedSource true = Arm64.Reg.x0 from rfl, saved, frame.2, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ (access.source i)
  · intro i
    rw [frame.1, frame.2, frameMem, writeWords_canWrite]
    exact access.locals i

theorem setup_from_caller (s : Arm64.State) (access : SetupAccess s) :
    ofLE (powerAccumulator (powerEntered s)) = 1 ∧
      powerInput (powerEntered s) = fieldAt s (s.readReg64 .x0) := by
  have frame := save_frame s access.save
  have saved := save_source s
  have original : fieldAt (powerSaved s) ((powerSaved s).readReg64 .x0) = fieldAt s (s.readReg64 .x0) := by
    rw [saved]
    apply fieldAt_agrees
    intro i
    rw [frame.2, frameMem]
    exact writeWords_outside _ _ _ _ _ (access.sourceApart i)
  have result := setup_initial (powerSaved s) (seed_grants s access)
  exact ⟨result.1, result.2.trans original⟩

theorem exponent_read (s : Arm64.State) (p : Word) (i : Fin 4) :
    s.mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) = exponentWord (ofLE (fieldAt s p)) i.val := by
  unfold fieldAt
  rw [exponent_word_eq]
  obtain ⟨i, bound⟩ := i
  interval_cases i <;> simp [exponentLimb, Crypto.X25519.Add.ARM64.readWords]

theorem returned_reference (base : Word) (s : Arm64.State) (access : SetupAccess s)
    (fits : ofLE (fieldAt s (s.readReg64 .x1)) < 2 ^ 255)
    (rounds : ∀ (n : Nat) (bound : n < 255),
      PowerRoundPlacement base (powerLoop base (powerEntered s) n) ⟨254 - n, by omega⟩
        (ofLE (fieldAt s (s.readReg64 .x1))))
    (copy : PowerCopyAccess (powerFinished base s))
    (destination : (powerFinished base s).readReg64 .x19 = s.readReg64 .x2)
    (restoreAligned : (((powerCopied (powerFinished base s)).sp + 64#64) &&& 15#64 == 0#64) = true)
    (restoreReadable : ∀ i : Fin 12, (powerCopied (powerFinished base s)).mem.canRead
      ((powerCopied (powerFinished base s)).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    RepresentsPower (fieldAt s (s.readReg64 .x0)) (fieldAt s (s.readReg64 .x1))
      (fieldAt (powerReturned (powerFinished base s)) (s.readReg64 .x2)) ∧
      (powerReturned (powerFinished base s)).readReg64 .x0 = 0#64 := by
  have start := setup_from_caller s access
  have inputs := loop_inputs base (powerEntered s) _ start.1 rounds
  have result := full_result base (powerEntered s) _ _ fits inputs
  have returned := return_value (powerFinished base s) copy restoreAligned restoreReadable
  refine ⟨?_, returned.2⟩
  rw [← destination, returned.1, ← start.2]
  exact result

end Crypto.Ed25519.FePow.ARM64
