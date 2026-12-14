import Proofs.AES128CTR.ARM64EncryptControl
import Proofs.AES128CTR.ARM64MixCall
import Proofs.AES128CTR.ARM64SboxABI

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (run_append)

def encryptRoundSboxEntry (s : Arm64.State) : Arm64.State := runDecoded [sboxCallSetup, encryptSboxCall] s

def encryptRoundMixEntry (s : Arm64.State) : Arm64.State :=
  runDecoded (mixCallSetup ++ [encryptMixCall]) (executeSbox (encryptRoundSboxEntry s))

def executeEncryptRound (s : Arm64.State) : Arm64.State :=
  runDecoded encryptRoundControl (executeMixCall (encryptRoundMixEntry s))

def encryptRoundKey (s : Arm64.State) (round : Fin 10) : BitVec 64 :=
  scheduleRegister s + BitVec.ofNat 64 (64 * (round.val + 1))

def encryptSboxKeyOutside (s : Arm64.State) (round : Fin 10) : Prop :=
  ∀ i j : Fin 8,
    let entry := encryptRoundSboxEntry s
    let byte := planeAddress (encryptRoundKey s round) i + BitVec.ofNat 64 j.val
    outsideSboxScratch (sboxStack entry) byte ∧
      32 ≤ (byte - sboxSavedBase (sboxStack entry)).toNat ∧ 64 ≤ (byte - blocksRegister s).toNat

structure EncryptRoundAccess (s : Arm64.State) (round : Fin 10) : Prop where
  subBytes : SboxAccess (encryptRoundSboxEntry s)
  mix : MixCallAccess (encryptRoundMixEntry s)
  selector : mixSelector (encryptRoundMixEntry s) = (if round.val = 9 then 0#64 else 1#64)
  sboxKey : encryptSboxKeyOutside s round

structure OutsideRoundFootprint (s : Arm64.State) (p : BitVec 64) : Prop where
  data : 64 ≤ (p - blocksRegister s).toNat
  substitution : outsideSboxScratch (sboxStack s) p
  saved : 32 ≤ (p - sboxSavedBase (sboxStack s)).toNat
  columns : 64 ≤ (p - mixStack s).toNat

structure EncryptRoundMemory (s out : Arm64.State) : Prop where
  cells : ∀ p, OutsideRoundFootprint s p → out.mem.cells p = s.mem.cells p
  readable : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true
  writable : ∀ p n, s.mem.canWrite p n = true → out.mem.canWrite p n = true

theorem encrypt_sbox_call_effect (s : Arm64.State) :
    let entry := encryptRoundSboxEntry s
    sboxBuffer entry = blocksRegister s ∧ scheduleRegister entry = scheduleRegister s ∧
      blocksRegister entry = blocksRegister s ∧ roundRegister entry = roundRegister s ∧
      entry.mem = s.mem ∧ entry.sp = s.sp ∧ entry.status = s.status ∧
      entry.readReg64 .lr = s.pc + 8#64 ∧ entry.pc = s.pc + 0x39c#64 := by
  let prepared := runDecoded [sboxCallSetup] s
  obtain ⟨buffer, schedule, blocks, round, mem, sp, status, pc⟩ := sbox_prepare s
  unfold encryptRoundSboxEntry
  change sboxBuffer (runDecoded [.bl 0x398#64] prepared) = _ ∧ _
  rw [call_step]
  refine ⟨buffer, schedule, blocks, round, mem, sp, status, ?_, ?_⟩
  · change prepared.pc + 4#64 = _
    rw [pc]
    simp [BitVec.add_assoc]
  · change prepared.pc + 0x398#64 = _
    rw [pc]
    simp [BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem encrypt_mix_call_from_sbox (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) (access : SboxAccess (encryptRoundSboxEntry s)) :
    let ready := encryptRoundMixEntry s
    let sub := executeSbox (encryptRoundSboxEntry s)
    mixBuffer ready = blocksRegister s ∧ mixKeyBuffer ready = encryptRoundKey s round ∧
      ready.readReg64 .x2 = s.pc + 0xc4c#64 + (if round.val = 9 then 0#64 else 8#64) ∧ scheduleRegister ready = scheduleRegister s ∧
      blocksRegister ready = blocksRegister s ∧ roundRegister ready = roundRegister s ∧
      ready.mem = sub.mem ∧ ready.sp = s.sp ∧ ready.status = s.status ∧
      ready.readReg64 .lr = s.pc + 36#64 ∧ ready.pc = s.pc + 0x9bc#64 := by
  let entry := encryptRoundSboxEntry s
  let sub := executeSbox entry
  obtain ⟨_, schedule, blocks, oldIndex, _, stack, status, link, _⟩ := encrypt_sbox_call_effect s
  obtain ⟨_, subSP, subStatus, subPC, _, _, _, _⟩ := sbox_execution_effect entry access
  let frame := sbox_register_frame entry access
  have afterSchedule : scheduleRegister sub = scheduleRegister s := (frame.regs 19 (by decide)).trans schedule
  have afterBlocks : blocksRegister sub = blocksRegister s := (frame.regs 20 (by decide)).trans blocks
  have afterRound : roundRegister sub = roundRegister s := (frame.regs 21 (by decide)).trans oldIndex
  let setup := runDecoded mixCallSetup sub
  obtain ⟨dataReg, keyReg, flag, sch, blk, rnd, mem, sp, live, pc⟩ := mix_prepare sub round (afterRound.trans index)
  unfold encryptRoundMixEntry
  rw [run_append, encryptMixCall, call_step]
  refine ⟨dataReg.trans afterBlocks, ?_, ?_, sch.trans afterSchedule, blk.trans afterBlocks, rnd.trans afterRound,
    mem, sp.trans (subSP.trans stack), live.trans (subStatus.trans status), ?_, ?_⟩
  · change setup.readReg64 .x1 = _
    rw [keyReg, afterSchedule, encryptRoundKey]
  · change setup.readReg64 .x2 = _
    rw [flag, subPC, link]
    simp [BitVec.add_assoc]
  · change setup.pc + 4#64 = _
    rw [pc, subPC, link]
    simp [BitVec.add_assoc]
  · change setup.pc + 0x99c#64 = _
    rw [pc, subPC, link]
    simp [BitVec.add_assoc]

theorem encrypt_mix_call_effect (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) (access : EncryptRoundAccess s round) :
    let ready := encryptRoundMixEntry s
    let sub := executeSbox (encryptRoundSboxEntry s)
    mixBuffer ready = blocksRegister s ∧ mixKeyBuffer ready = encryptRoundKey s round ∧
      ready.readReg64 .x2 = s.pc + 0xc4c#64 + (if round.val = 9 then 0#64 else 8#64) ∧ scheduleRegister ready = scheduleRegister s ∧
      blocksRegister ready = blocksRegister s ∧ roundRegister ready = roundRegister s ∧
      ready.mem = sub.mem ∧ ready.sp = s.sp ∧ ready.status = s.status ∧
      ready.readReg64 .lr = s.pc + 36#64 ∧ ready.pc = s.pc + 0x9bc#64 :=
  encrypt_mix_call_from_sbox s round index access.subBytes

attribute [local irreducible] executeSbox executeMixCall encryptRoundMixEntry encryptRoundSboxEntry

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem encrypt_round_effect (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) (access : EncryptRoundAccess s round) :
    let out := executeEncryptRound s
    planeFrom out (blocksRegister s) = mixRound (substitute (planeFrom s (blocksRegister s)))
      (planeFrom s (encryptRoundKey s round)) (round.val != 9) ∧
      scheduleRegister out = scheduleRegister s ∧ blocksRegister out = blocksRegister s ∧
      roundRegister out = BitVec.ofNat 64 (round.val + 2) ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = (if round.val = 9 then s.pc + 48#64 else s.pc) ∧ EncryptRoundMemory s out := by
  let entry := encryptRoundSboxEntry s
  let sub := executeSbox entry
  let ready := encryptRoundMixEntry s
  let mixed := executeMixCall ready
  obtain ⟨buffer, _, _, _, subMem, subStack, _, _, _⟩ := encrypt_sbox_call_effect s
  obtain ⟨sboxValue, _, _, _, _, keep, keepRead, keepWrite⟩ := sbox_execution_effect entry access.subBytes
  obtain ⟨dataReg, keyReg, mode, schedule, blocks, oldRound, readyMem, sp, status, link, _⟩ :=
    encrypt_mix_call_effect s round index access
  obtain ⟨mixedValue, mixedSP, mixedStatus, mixedPC, mixKeep, mixRead, mixWrite⟩ := mix_call_effect ready access.mix
  let frame := mix_call_register_frame ready
  have indexStill : roundRegister mixed = BitVec.ofNat 64 (round.val + 1) :=
    (frame.regs 21 (by decide)).trans (oldRound.trans index)
  obtain ⟨next, keptSchedule, keptBlocks, mem, stack, live, pc⟩ := encrypt_round_control_effect mixed round indexStill
  refine ⟨?_, keptSchedule.trans ((frame.regs 19 (by decide)).trans schedule),
    keptBlocks.trans ((frame.regs 20 (by decide)).trans blocks), next, stack.trans (mixedSP.trans sp),
    live.trans (mixedStatus.trans status), ?_, ⟨?_, ?_, ?_⟩⟩
  · change planeFrom (runDecoded encryptRoundControl mixed) (blocksRegister s) = _
    unfold planeFrom
    rw [mem]
    change planeFrom mixed (blocksRegister s) = _
    have sboxData : planeFrom ready (mixBuffer ready) = substitute (planeFrom s (blocksRegister s)) := by
      have observed : planeFrom ready (mixBuffer ready) = readPlanes sub.mem (sboxBuffer entry) := by
        funext i
        change ready.mem.read64 (planeAddress (mixBuffer ready) i) = sub.mem.read64 (planeAddress (sboxBuffer entry) i)
        rw [readyMem, dataReg, buffer]
      rw [observed, sboxValue, buffer, subMem]
      rfl
    have keyData : planeFrom ready (mixKeyBuffer ready) = planeFrom s (encryptRoundKey s round) := by
      funext i
      change ready.mem.read64 (planeAddress (mixKeyBuffer ready) i) = s.mem.read64 (planeAddress (encryptRoundKey s round) i)
      rw [readyMem, keyReg, ← subMem]
      apply read64_eq_of_cells
      intro j
      obtain ⟨scratch, saved, data⟩ := access.sboxKey i j
      exact keep _ scratch saved (by rwa [buffer])
    rw [congrArg (planeFrom mixed) dataReg.symm, mixedValue, sboxData, keyData, access.selector]
    change mixRound _ _ ((if round.val = 9 then (0#64) else 1#64) != 0#64) = mixRound _ _ (!(round.val == 9))
    by_cases last : round.val = 9
    · rw [if_pos last, last]; rfl
    · rw [if_neg last, show (round.val == 9) = false from beq_eq_false_iff_ne.mpr last]; rfl
  · change (runDecoded encryptRoundControl mixed).pc = _
    rw [pc, mixedPC, link]
    by_cases last : round.val = 9 <;> simp [last, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro p outside
    change (runDecoded encryptRoundControl mixed).mem.cells p = _
    rw [mem, mixKeep p (by rw [dataReg]; exact outside.data) (fun _ => by rw [mixStack, sp]; exact outside.columns), readyMem]
    rw [keep p (by rw [sboxStack, subStack]; exact outside.substitution)
      (by rw [sboxStack, subStack]; exact outside.saved) (by rw [buffer]; exact outside.data), subMem]
  · intro p n allowed
    change (runDecoded encryptRoundControl mixed).mem.canRead p n = true
    rw [mem]
    apply mixRead
    rw [readyMem]
    apply keepRead
    rwa [subMem]
  · intro p n allowed
    change (runDecoded encryptRoundControl mixed).mem.canWrite p n = true
    rw [mem]
    apply mixWrite
    rw [readyMem]
    apply keepWrite
    rwa [subMem]

end Crypto.AES128CTR.ARM64
