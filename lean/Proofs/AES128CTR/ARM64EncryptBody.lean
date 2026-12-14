import Proofs.AES128CTR.ARM64EncryptInitial

namespace Crypto.AES128CTR.ARM64

open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_outside)

structure EncryptBodyAccess (s : Arm64.State) : Prop where
  initial : EncryptInitialAccess s
  rounds : ∀ r : Fin 10, EncryptRoundAccess (encryptRounds (prepareEncryptRounds s) r.val) r
  disjoint : EncryptScheduleOutside s
  finalRead : FixedBitsliceReads (encryptBitsliceEntry (encryptRounds (prepareEncryptRounds s) 10) 1#16 0x24#64) 1#64

def executeEncryptBody (s : Arm64.State) : Arm64.State :=
  encryptBitslice (encryptRounds (prepareEncryptRounds s) 10) 1#16 0x24#64

attribute [local irreducible] encryptRounds prepareEncryptRounds encryptBitslice

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
theorem encrypt_body_effect (s : Arm64.State) (access : EncryptBodyAccess s) :
    let out := executeEncryptBody s
    planeFrom out (blocksRegister s) = encryptWords (readSchedule s) (planeFrom s (blocksRegister s)) ∧
      scheduleRegister out = scheduleRegister s ∧ blocksRegister out = blocksRegister s ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 108#64 ∧ EncryptRoundMemory s out := by
  let ready := prepareEncryptRounds s
  obtain ⟨prepared, keys, schedule, blocks, index, sp, live, pc, cells, readable, writable⟩ :=
    prepare_encrypt_rounds s access.initial
  have outsideReady (p : BitVec 64) (h : OutsideRoundFootprint s p) : OutsideRoundFootprint ready p := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [blocks]
      exact h.data
    · rw [sboxStack, sp]
      exact h.substitution
    · rw [sboxStack, sp]
      exact h.saved
    · rw [mixStack, sp]
      exact h.columns
  have separated : EncryptScheduleOutside ready := by
    intro r i j
    have key : scheduleAt ready r = scheduleAt s r := by rw [scheduleAt, scheduleAt, schedule]
    rw [key]
    exact outsideReady _ (access.disjoint r i j)
  let rounds := encryptRounds ready 10
  obtain ⟨roundValue, roundSchedule, roundBlocks, _, roundSP, roundLive, roundPC, frame⟩ :=
    encrypt_rounds_effect ready index access.rounds separated 10 (by decide)
  have space (i : Fin 8) : rounds.mem.canWrite (blocksRegister rounds + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [roundBlocks, blocks]
    exact frame.writable _ _ (writable _ _ (access.initial.dataWrite i))
  let out := executeEncryptBody s
  obtain ⟨result, value, outSchedule, outBlocks, outSP, outLive, outPC⟩ :=
    encrypt_bitslice_effect rounds 1#16 0x24#64 access.finalRead space
  change out.mem = _ at result
  change planeFrom out (blocksRegister rounds) = _ at value
  change out.pc = _ at outPC
  refine ⟨?_, outSchedule.trans (roundSchedule.trans schedule), outBlocks.trans (roundBlocks.trans blocks),
    outSP.trans (roundSP.trans sp), outLive.trans (roundLive.trans live), ?_, ⟨?_, ?_, ?_⟩⟩
  · change planeFrom out (blocksRegister s) = _
    have entryData : planeFrom ready (blocksRegister ready) =
        xorPlanes (bitslice (planeFrom s (blocksRegister s))) (readSchedule s 0) := by
      rw [blocks]
      exact prepared
    have origKeys : readSchedule ready = readSchedule s := funext keys
    rw [congrArg (planeFrom out) (roundBlocks.trans blocks).symm, value, encryptTranspose,
      if_neg (by decide : (1#16 : BitVec 16) ≠ 0#16), roundBlocks, roundValue, entryData, origKeys,
      round_values_encrypt, encryptWords]
  · change out.pc = _
    rw [outPC, roundPC, pc]
    simp [BitVec.add_assoc]
  · intro p h
    change out.mem.cells p = s.mem.cells p
    rw [result, roundBlocks, blocks]
    exact (writeWords_outside _ _ _ _ _ h.data).trans
      ((frame.cells p (outsideReady p h)).trans (cells p h.data))
  · intro p n allowed
    change out.mem.canRead p n = true
    rw [result]
    exact writeWords_canRead _ _ _ _ _ _ (frame.readable p n (readable p n allowed))
  · intro p n allowed
    change out.mem.canWrite p n = true
    rw [result, writeWords_canWrite]
    exact frame.writable p n (writable p n allowed)

end Crypto.AES128CTR.ARM64
