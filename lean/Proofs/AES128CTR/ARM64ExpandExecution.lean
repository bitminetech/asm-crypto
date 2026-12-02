import Proofs.AES128CTR.ARM64ExpandEntry
import Proofs.AES128CTR.ARM64RawLoop
import Proofs.AES128CTR.ARM64ScheduleLoop

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (address_reconstruct runDecoded write64_byte write64_cells_outside)
open Crypto.ChaCha20 (atByte atByte_add atByte_delta)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Reference (AES128Key aes128Expand)

private theorem initial_key_byte (s : Arm64.State) (i : Fin 16) :
    (initialKeyMemory s).read8 (s.sp + BitVec.ofNat 64 i.val) = s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) := by
  have bound := i.isLt
  let src := s.readReg64 .x0
  let low := s.mem.write64 s.sp (s.mem.read64 src)
  change (low.write64 (s.sp + 8#64) (s.mem.read64 (src + 8#64))).read8 _ = _
  by_cases first : i.val < 8
  · let k : Fin 8 := ⟨i.val, first⟩
    have apart : 8 ≤ ((s.sp + BitVec.ofNat 64 i.val) - (s.sp + 8#64)).toNat := by
      rw [← BitVec.sub_sub, BitVec.add_comm s.sp, BitVec.add_sub_cancel, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
      change 8 ≤ ((2 ^ 64 - 8) + i.val) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have same := write64_cells_outside low (s.sp + 8#64) _ (s.mem.read64 (src + 8#64)) apart
    have byteSame : (low.write64 (s.sp + 8#64) (s.mem.read64 (src + 8#64))).read8
        (s.sp + BitVec.ofNat 64 i.val) = low.read8 (s.sp + BitVec.ofNat 64 i.val) := by
      simp only [Arm64.Memory.read8, same]
    exact byteSame.trans ((write64_byte _ _ _ k).trans (read64_byte _ _ k))
  · let k : Fin 8 := ⟨i.val - 8, by omega⟩
    have address (base : BitVec 64) : base + 8#64 + BitVec.ofNat 64 k.val = base + BitVec.ofNat 64 i.val := by
      rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + k.val = i.val by dsimp [k]; omega]
    rw [← address s.sp, ← address src, write64_byte _ _ _ k, read64_byte _ _ k]

theorem initial_key_word (s : Arm64.State) (key : AES128Key)
    (bytes : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (i : Fin 4) : (initialKeyMemory s).read32 (rawWordAddress s i.val) = (initialWords key).getD i.val 0 := by
  have index := i.isLt
  have get : (initialWords key).getD i.val 0 = packWord (Vector.ofFn fun j : Fin 4 =>
      key[4 * i.val + j.val]'(by change _ < 16; have := j.isLt; omega)) := by
    simp [initialWords, Array.getD, index]
  have octet (j : Fin 4) : (initialKeyMemory s).read8 (rawWordAddress s i.val + BitVec.ofNat 64 j.val) =
      (key[4 * i.val + j.val]'(by change _ < 16; have := j.isLt; omega)).toBitVec := by
    let k : Fin 16 := ⟨4 * i.val + j.val, by have := j.isLt; omega⟩
    have address : rawWordAddress s i.val + BitVec.ofNat 64 j.val = s.sp + BitVec.ofNat 64 k.val := by
      simp only [rawWordAddress, k, BitVec.add_assoc, BitVec.ofNat_add]
    rw [address, initial_key_byte]
    exact bytes k
  rw [get]
  simp only [Arm64.Memory.read32, packWord, Vector.getElem_ofFn]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (octet 3) (octet 2)) (octet 1)) (octet 0)

def resetScheduleIndex : Arm64.Instr := .moveWide .W64 .MOVZ .x21 0#16 0

theorem reset_schedule_index_bound :
    ((expandInstructions.drop (0xa8 / 4)).take 1).mapM decodeChunk = some [resetScheduleIndex] := by
  decide +kernel

def beginSchedule (s : Arm64.State) : Arm64.State := runDecoded [resetScheduleIndex] s

theorem begin_schedule_effect (s : Arm64.State) :
    let out := beginSchedule s
    out.readReg64 .x21 = 0#64 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧ out.mem = s.mem ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [beginSchedule, resetScheduleIndex, runDecoded,
    Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC]

def expandInitialState (s : Arm64.State) : Arm64.State := runDecoded expandEntryCode s
def expandScheduleEntry (s : Arm64.State) : Arm64.State := beginSchedule (runRawExpansion (expandInitialState s) 40)
def runKeyExpansion (s : Arm64.State) : Arm64.State := runScheduleRounds (expandScheduleEntry s) 11

structure ExpandKeyAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  sourceLow : s.mem.canRead (s.readReg64 .x0) 8 = true
  sourceHigh : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true
  stackLow : s.mem.canWrite s.sp 8 = true
  stackHigh : s.mem.canWrite (s.sp + 8#64) 8 = true
  raw : RawExpansionAccess (expandInitialState s) 40
  rounds : ∀ i < 11, ExpandRoundAccess (runScheduleRounds (expandScheduleEntry s) i)
  separate : ScheduleDisjoint (expandScheduleEntry s)

attribute [local irreducible] expandInitialState beginSchedule runRawExpansion runScheduleRounds

set_option maxRecDepth 8192 in
theorem key_expansion_body_ref (s : Arm64.State) (key : AES128Key) (access : ExpandKeyAccess s)
    (bytes : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    let out := runKeyExpansion s
    (∀ (r : Fin 11) (b : Fin 4),
      blockInPlanes (subWordPlanes out (s.readReg64 .x1 + (BitVec.ofNat 64 r.val <<< 6))) b =
        EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand key) r.val (by omega)) ∧
    out.readReg64 .x20 = s.readReg64 .x1 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 188#64 := by
  let start := expandInitialState s
  let raw := runRawExpansion start 40
  let rounds := expandScheduleEntry s
  let out := runKeyExpansion s
  have entry : start = runDecoded expandEntryCode s := by unfold start expandInitialState; rfl
  obtain ⟨mem, _, schedule, index, _, stack, live, pc⟩ :=
    expand_key_entry_effect s access.aligned access.sourceLow access.sourceHigh access.stackLow access.stackHigh
  rw [← entry] at mem schedule index stack live pc
  have initial (i : Fin 44) (first : i.val < 4) : start.mem.read32 (rawWordAddress start i.val) = (initialWords key).getD i.val 0 := by
    rw [mem, show rawWordAddress start i.val = rawWordAddress s i.val by unfold rawWordAddress; rw [stack]]
    exact initial_key_word s key bytes ⟨i.val, first⟩
  obtain ⟨_, _, rawSchedule, _, rawSP, rawLive, rawPC⟩ :=
    raw_expansion_effect start key 40 (by decide) index initial access.raw
  obtain ⟨zero, roundSchedule, roundMem, roundSP, roundLive, roundPC⟩ := begin_schedule_effect raw
  have dest : rounds.readReg64 .x20 = s.readReg64 .x1 := roundSchedule.trans (rawSchedule.trans schedule)
  have roundWords (i : Fin 44) : rounds.mem.read32 (rawWordAddress rounds i.val) = (expandWords key).getD i.val 0 := by
    change (beginSchedule raw).mem.read32 (rawWordAddress (beginSchedule raw) i.val) = _
    rw [roundMem, show rawWordAddress (beginSchedule raw) i.val = rawWordAddress raw i.val by unfold rawWordAddress; rw [roundSP]]
    exact raw_expansion_words start key index initial access.raw i
  obtain ⟨_, _, outSchedule, _, outSP, outLive, outPC⟩ :=
    schedule_rounds_effect rounds 11 (by decide) zero access.rounds access.separate
  refine ⟨?_, outSchedule.trans dest, outSP.trans (roundSP.trans (rawSP.trans stack)),
    outLive.trans (roundLive.trans (rawLive.trans live)), ?_⟩
  · intro r b
    have result := schedule_rounds_ref rounds key zero access.rounds access.separate roundWords r b
    change blockInPlanes (subWordPlanes out (scheduleSlot rounds r.val)) b = _ at result
    simpa only [scheduleSlot, dest] using result
  · change out.pc = _
    change out.pc = rounds.pc + 48#64 at outPC
    change rounds.pc = raw.pc + 4#64 at roundPC
    change raw.pc = start.pc + 112#64 at rawPC
    rw [outPC, roundPC, rawPC, pc]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem key_expansion_body_cells (s : Arm64.State) (key : AES128Key) (access : ExpandKeyAccess s)
    (bytes : ∀ i : Fin 16, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (p : BitVec 64) (outside : OutsideRawExpansion s p)
    (scheduleOutside : ∀ i : Fin 11, 64 ≤ (p - (s.readReg64 .x1 + (BitVec.ofNat 64 i.val <<< 6))).toNat) :
    (runKeyExpansion s).mem.cells p = s.mem.cells p := by
  let start := expandInitialState s
  let raw := runRawExpansion start 40
  let rounds := expandScheduleEntry s
  have entry : start = runDecoded expandEntryCode s := by unfold start expandInitialState; rfl
  obtain ⟨mem, _, schedule, index, _, stack, _, _⟩ :=
    expand_key_entry_effect s access.aligned access.sourceLow access.sourceHigh access.stackLow access.stackHigh
  rw [← entry] at mem schedule index stack
  have initial (i : Fin 44) (first : i.val < 4) : start.mem.read32 (rawWordAddress start i.val) = (initialWords key).getD i.val 0 := by
    rw [mem, show rawWordAddress start i.val = rawWordAddress s i.val by unfold rawWordAddress; rw [stack]]
    exact initial_key_word s key bytes ⟨i.val, first⟩
  have rawCells := raw_expansion_cells start key 40 (by decide) index initial access.raw p (outside.of_stack stack)
  have raws := (raw_expansion_effect start key 40 (by decide) index initial access.raw).2.2.1
  obtain ⟨zero, dest, memory, _, _, _⟩ := begin_schedule_effect raw
  have base : rounds.readReg64 .x20 = s.readReg64 .x1 := dest.trans (raws.trans schedule)
  have away (i : Fin 11) (_ : i.val < 11) : 64 ≤ (p - scheduleSlot rounds i.val).toNat := by
    rw [scheduleSlot, base]
    exact scheduleOutside i
  have roundCells := (schedule_rounds_effect rounds 11 (by decide) zero access.rounds access.separate).2.1 p away
  have transition : rounds.mem.cells p = raw.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) memory
  have initialCells : start.mem.cells p = s.mem.cells p := by
    have second : 8 ≤ (p - (s.sp + 8#64)).toNat := by
      by_contra! nearby
      let d := (p - (s.sp + 8#64)).toNat
      change d < 8 at nearby
      have pos : atByte (atByte s.sp 8) d = p := address_reconstruct _ _
      rw [atByte_add] at pos
      have away := outside.words
      rw [← pos, atByte_delta _ _ (by omega)] at away
      omega
    rw [mem, initialKeyMemory, write64_cells_outside _ _ _ _ second]
    exact write64_cells_outside _ _ _ _ (Nat.le_trans (by decide) outside.words)
  exact roundCells.trans (transition.trans (rawCells.trans initialCells))

end Crypto.AES128CTR.ARM64
