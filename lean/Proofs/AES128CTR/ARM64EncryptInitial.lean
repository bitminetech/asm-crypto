import Proofs.AES128CTR.ARM64EncryptBitslice
import Proofs.AES128CTR.ARM64EncryptRounds

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_canRead writeWords_canWrite writeWords_outside writeWords_word)

structure EncryptInitialAccess (s : Arm64.State) : Prop where
  reads : FixedBitsliceReads (encryptBitsliceEntry s 0#16 0x84#64) 0#64
  dataRead : ∀ i : Fin 8, s.mem.canRead (planeAddress (blocksRegister s) i) 8 = true
  dataWrite : ∀ i : Fin 8, s.mem.canWrite (planeAddress (blocksRegister s) i) 8 = true
  firstKey : ∀ i : Fin 8, s.mem.canRead (planeAddress (scheduleRegister s) i) 8 = true
  keyOutside : ∀ (round : Fin 11) (i j : Fin 8),
    64 ≤ ((planeAddress (scheduleAt s round) i + BitVec.ofNat 64 j.val) - blocksRegister s).toNat

private def initialPhases (transpose addKey : Arm64.State → Arm64.State) (s : Arm64.State) : Arm64.State :=
  runDecoded [initializeRound] (addKey (runDecoded [initializeKeyIndex] (transpose s)))

def prepareEncryptRounds (s : Arm64.State) : Arm64.State :=
  initialPhases (fun c => encryptBitslice c 0#16 0x84#64) (fun c => applyRoundKey .initial c 8) s

def EncryptInitialResult (s out : Arm64.State) : Prop :=
  planeFrom out (blocksRegister s) = xorPlanes (bitslice (planeFrom s (blocksRegister s))) (readSchedule s 0) ∧
    (∀ r : Fin 11, readSchedule out r = readSchedule s r) ∧ scheduleRegister out = scheduleRegister s ∧
    blocksRegister out = blocksRegister s ∧ roundRegister out = 1#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧
    out.pc = s.pc + 48#64 ∧ (∀ p, 64 ≤ (p - blocksRegister s).toNat → out.mem.cells p = s.mem.cells p) ∧
    (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧
    (∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true)

set_option maxRecDepth 4096 in
private theorem initial_phases_effect (transpose addKey : Arm64.State → Arm64.State)
    (s : Arm64.State) (access : EncryptInitialAccess s)
    (transposeEffect : let out := transpose s
      out.mem = writeWords s.mem (blocksRegister s) (fun i => encryptTranspose s 0#16 (Fin.ofNat 8 i)) 8 ∧
        planeFrom out (blocksRegister s) = encryptTranspose s 0#16 ∧ scheduleRegister out = scheduleRegister s ∧
        blocksRegister out = blocksRegister s ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64)
    (keyEffect : ∀ c, roundKeyOffset .initial c = 0#64 → RoundKeyAccess .initial c →
      let out := addKey c
      out.mem = writeWords c.mem (roundKeyStateBase .initial c) (roundKeyWord .initial c) 8 ∧
        roundKeyStateBase .initial out = roundKeyStateBase .initial c ∧ roundKeyBase .initial out = roundKeyBase .initial c ∧
        out.sp = c.sp ∧ out.status = c.status ∧ out.pc = c.pc + 28#64) :
    EncryptInitialResult s (initialPhases transpose addKey s) := by
  let bits := transpose s
  obtain ⟨transposedMem, transposed, schedule, blocks, sp, status, pc⟩ := transposeEffect
  let ready := runDecoded [initializeKeyIndex] bits
  have readyMem : ready.mem = bits.mem := rfl
  have readyData : roundKeyStateBase .initial ready = blocksRegister s := blocks
  have readyKey : roundKeyBase .initial ready = scheduleRegister s := schedule
  have readKey : RoundKeyAccess .initial ready := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [readyData, readyMem, transposedMem]
      exact writeWords_canRead _ _ _ _ _ _ (access.dataRead i)
    · intro i
      rw [readyKey, readyMem, transposedMem]
      exact writeWords_canRead _ _ _ _ _ _ (access.firstKey i)
    · intro i
      rw [readyData, readyMem, transposedMem, writeWords_canWrite]
      exact access.dataWrite i
    · intro i j
      rw [readyKey, readyData]
      have separated := access.keyOutside 0 i j
      simpa [scheduleAt, planeAddress] using separated
  let keyed := addKey ready
  obtain ⟨keyedMem, dataReg, keyReg, keyedSP, keyedStatus, keyedPC⟩ := keyEffect ready (by rfl) readKey
  let out := initialPhases transpose addKey s
  have memAfter : out.mem = keyed.mem := rfl
  have keeps (p : BitVec 64) (outside : 64 ≤ (p - blocksRegister s).toNat) : out.mem.cells p = s.mem.cells p := by
    rw [memAfter, keyedMem, readyData, readyMem, transposedMem]
    exact (writeWords_outside _ _ _ _ _ outside).trans (writeWords_outside _ _ _ _ _ outside)
  have scheduleAfter : scheduleRegister out = scheduleRegister s := keyReg.trans readyKey
  refine ⟨?_, ?_, scheduleAfter, dataReg.trans readyData, rfl, keyedSP.trans sp, keyedStatus.trans status, ?_, keeps, ?_, ?_⟩
  · funext i
    change out.mem.read64 (planeAddress (blocksRegister s) i) = _
    rw [memAfter, keyedMem, readyData]
    change (writeWords ready.mem (blocksRegister s) (roundKeyWord .initial ready) 8).read64
      (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) = _
    rw [writeWords_word _ _ _ _ _ i.isLt (by decide), roundKeyWord, readyData, readyKey, readyMem]
    have lane := congrFun transposed i
    change bits.mem.read64 (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) = _ at lane
    have useKey : bits.mem.read64 (scheduleRegister s + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.read64 (scheduleRegister s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [transposedMem]
      exact writeWords_outside _ _ _ _ _ (by simpa [scheduleAt, planeAddress] using access.keyOutside 0 i j)
    rw [lane, useKey]
    simp [encryptTranspose, xorPlanes, readSchedule, scheduleAt, planeFrom]
  · intro round
    have key : scheduleAt out round = scheduleAt s round := by rw [scheduleAt, scheduleAt, scheduleAfter]
    funext i
    change out.mem.read64 (planeAddress (scheduleAt out round) i) = s.mem.read64 (planeAddress (scheduleAt s round) i)
    rw [key]
    apply read64_eq_of_cells
    intro j
    exact keeps _ (access.keyOutside round i j)
  · change keyed.pc + 4#64 = _
    rw [keyedPC]
    change bits.pc + 4#64 + 28#64 + 4#64 = _
    rw [pc]
    simp [BitVec.add_assoc]
  · intro p n allowed
    change out.mem.canRead p n = true
    rw [memAfter, keyedMem, readyMem, transposedMem]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ allowed)
  · intro p n allowed
    change out.mem.canWrite p n = true
    rwa [memAfter, keyedMem, readyMem, transposedMem, writeWords_canWrite, writeWords_canWrite]

attribute [local irreducible] encryptBitslice applyRoundKey

set_option maxRecDepth 4096 in
theorem prepare_encrypt_rounds (s : Arm64.State) (access : EncryptInitialAccess s) :
    EncryptInitialResult s (prepareEncryptRounds s) := by
  unfold prepareEncryptRounds
  refine initial_phases_effect _ _ s access (encrypt_bitslice_effect s 0#16 0x84#64 access.reads access.dataWrite) ?_
  intro c zero grants
  obtain ⟨mem, _, data, key, stack, live, _, pc⟩ := apply_round_key_effect .initial c 8 (by decide) zero grants
  exact ⟨mem, data, key, stack, live, pc⟩

end Crypto.AES128CTR.ARM64
