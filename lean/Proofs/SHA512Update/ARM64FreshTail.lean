import Proofs.SHA512Update.ARM64TailAdmission
import Proofs.SHA512Update.ARM64FullRefillDirect

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (hashAddress)
open Crypto.SHA512Blocks.ARM64 (returned CompressionResult argumentBlocks snapshot)
open Crypto.SHA512Blocks.ARM64.Caller (fullEntry direct_effect countStored UpdateTailGrants)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister)
open Crypto.ARM64.Imported (write64_cells_outside caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

theorem direct_saves {base : Word} {entry s : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (pc : s.pc = base + 156#64) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (s.sp + 96#64) 8 = true)
    (stack : s.sp = entry.sp - 112#64) (context : s.readReg64 .x19 = entry.readReg64 .x0)
    (before : ∀ i : Fin 12, s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
      entry.readReg64 (savedRegister i.val))
    {n : Word} (core : CompressionResult (fullEntry s) (returned (fullEntry s) n.toNat)
      (argumentBlocks (snapshot (fullEntry s) n))) :
    ∀ i : Fin 12, (returned (fullEntry s) n.toNat).mem.read64
      (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) = entry.readReg64 (savedRegister i.val) := by
  intro i
  rw [← before i, stack]
  apply read64_eq_of_cells
  intro j
  let c := fullEntry s
  let out := returned c n.toNat
  let off := 8 * i.val + j.val
  let save := regionSlice (initialFrame entry) 640 96
  let p := entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have fits : 640 + 96 ≤ (initialFrame entry).bytes := by change 736 ≤ 752; decide
  have word : off < 96 := by have := i.isLt; have := j.isLt; omega
  have ptr : p = save.base + BitVec.ofNat 64 off := by
    change _ = entry.sp - 752#64 + 640#64 + BitVec.ofNat 64 off
    have h : entry.sp - 112#64 = entry.sp - 752#64 + 640#64 := by bv_omega
    unfold p
    rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]
  have inSave : save.Contains p := by
    rw [ptr]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.frameValid fits) _ word
  have into := direct_effect s pc aligned writable
  have chain : hashAddress c = entry.readReg64 .x0 := into.context.trans context
  have framePos : c.sp - 640#64 = (initialFrame entry).base := by
    change _ = entry.sp - 752#64
    rw [show c.sp = s.sp from into.stack, stack, BitVec.sub_sub]
    rfl
  let hash := regionSlice (initialContext entry) 0 64
  have hashFits : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
  have outHash : ¬ hash.Contains p := by
    intro hit
    exact caller.contextFrame p ⟨regionSlice_inside _ _ _ caller.contextValid hashFits _ hit,
      regionSlice_inside _ _ _ caller.frameValid fits _ inSave⟩
  let frame := regionSlice (initialFrame entry) 0 640
  have frameFits : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
  have outFrame : ¬ frame.Contains p := fun hit =>
    regionSlices_disjoint _ _ _ _ _ caller.frameValid (by decide : 0 + 640 ≤ 640) fits p ⟨hit, inSave⟩
  have frameGap : 640 ≤ (p - (c.sp - 640#64)).toNat := by
    rw [framePos]
    have addr : frame.base = (initialFrame entry).base := BitVec.add_zero _
    rw [← addr]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.frameValid frameFits) _ outFrame
  have hashGap : 64 ≤ (p - hashAddress c).toNat := by
    rw [chain]
    have addr : hash.base = entry.readReg64 .x0 := BitVec.add_zero _
    rw [← addr]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.contextValid hashFits) _ outHash
  let slot := regionSlice (initialFrame entry) 736 8
  have slotFits : 736 + 8 ≤ (initialFrame entry).bytes := by change 744 ≤ 752; decide
  have noSlot : ¬ slot.Contains p := fun hit =>
    regionSlices_disjoint _ _ _ _ _ caller.frameValid (by decide : 640 + 96 ≤ 736) slotFits p ⟨inSave, hit⟩
  have slotGap : 8 ≤ (p - (s.sp + 96#64)).toNat := by
    have addr : s.sp + 96#64 = slot.base := by
      change _ = entry.sp - 752#64 + 736#64
      rw [stack]
      bv_omega
    rw [addr]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.frameValid slotFits) _ noSlot
  have frameMemory : out.mem.cells p = c.mem.cells p := core.outside p frameGap hashGap
  have point : c.mem = countStored s := into.memory
  rw [point] at frameMemory
  exact frameMemory.trans (write64_cells_outside _ _ _ _ slotGap)

theorem shifted_blocks (x : Word) : (x >>> 7 <<< 7).toNat = 128 * (x.toNat / 128) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change (x.toNat / 128 * 128) % 2^64 = 128 * (x.toNat / 128)
  rw [Nat.mod_eq_of_lt (by have := x.isLt; omega), Nat.mul_comm]

theorem fresh_tail_admission {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (empty : fill entry = 0#64) (someBlocks : messageCount entry >>> 7 ≠ 0#64) :
    let q := messageCount entry >>> 7
    let t := returned (fullEntry (tailOnly entry)) q.toNat
    UpdateTailGrants entry t (message.bytes.size % 128) := by
  let s := tailOnly entry
  let q := messageCount entry >>> 7
  let c := fullEntry s
  let t := returned c q.toNat
  let start := 128 * (message.bytes.size / 128)
  let n := message.bytes.size % 128
  obtain ⟨aligned, writable, rights⟩ := fresh_direct_admission caller permissions empty
  obtain ⟨ran, _, _, _, _, core, _, _, state, input, remain⟩ :=
    no_buffer_direct caller.opening caller.descriptor empty someBlocks aligned writable rights
  have front := described_replays caller.opening caller.descriptor
  have pc : (described entry).pc = base + 148#64 := by rw [front.cursor, if_pos empty]
  obtain ⟨_, gate, callPC⟩ := routeBlocks pc front.live front.text
  rw [front.remaining, if_neg someBlocks] at callPC
  have saved : ∀ i : Fin 12, s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
      entry.readReg64 (savedRegister i.val) := by
    intro i
    have sp : s.sp = entry.sp - 112#64 := gate.stack.trans front.stack
    rw [show s.mem = _ from gate.memory, sp]
    exact saved_words_described caller.opening i
  have into := direct_effect s callPC aligned writable
  have stack : t.sp = entry.sp - 112#64 := core.stack.trans (into.stack.trans (gate.stack.trans front.stack))
  have vals := direct_saves caller callPC aligned writable (gate.stack.trans front.stack)
    (gate.context.trans front.context) saved core
  have bytes : (q <<< 7) = BitVec.ofNat 64 start := by
    have total := (messageCount entry).isLt
    rw [caller.payload_count] at total
    apply BitVec.eq_of_toNat_eq
    change (messageCount entry >>> 7 <<< 7).toNat = (BitVec.ofNat 64 start).toNat
    rw [shifted_blocks, caller.payload_count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [start]; omega)]
  have ptr : t.readReg64 .x20 = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + start) := by
    rw [input, bytes, messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  have leftover : t.readReg64 .x21 &&& 127#64 = BitVec.ofNat 64 n := by
    have tiny : n < 2^64 := by
      dsimp [n]
      have := Nat.mod_lt message.bytes.size (by decide : 0 < 128)
      omega
    rw [remain]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, caller.payload_count, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt tiny]
  have site : TailSite entry t message start n :=
    ⟨stack, state, ptr, by dsimp [start, n]; omega, by dsimp [n]; omega, leftover,
      fun i => by rw [stack]; exact vals i⟩
  obtain ⟨_, trail⟩ := ran
  exact tail_admission caller trail site

end Crypto.SHA512Update.ARM64
