import Proofs.HKDFSHA256.ARM64ExpandInfo
import Proofs.HKDFSHA256.MemoryFrame
import Proofs.HMACSHA256.ARM64Pad

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid regionSlice_subset
  regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution runRange routineAddress pad_bytes pad_preserves_gpr PadSite rangeEvents)
open EthLib.Cryptography.Hash

open Crypto.HMACSHA256.ARM64 (GrantsPreserved localBodies)

set_option maxRecDepth 8192
set_option maxHeartbeats 4700000

def iterationPad (b : ExpandBuffers) (iteration : Nat) : Addr :=
  b.scratch.base + BitVec.ofNat 64 (if iteration = 0 then 64 else 32)

structure PadArguments (base : Addr) (b : ExpandBuffers) (s t : Arm64.State) (prk info : ByteList)
    (length iteration : Nat) : Prop where
  pc : t.pc = routineAddress base expand + 0x140#64
  sp : t.sp = localStack s
  live : t.status = .Running
  pointer : t.readReg64 .x8 = iterationPad b iteration
  keyPointer : t.readReg64 .x12 = localStack s + 96#64
  mask : t.readReg64 .x28 = 0x3636363636363636#64
  scratch : t.readReg64 .x21 = b.scratch.base
  key : ∀ i : Fin 64, t.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  size : t.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  offset : t.mem.read64 (b.scratch.base + 16#64) = BitVec.ofNat 64 (if iteration = 0 then 56 else 24)
  count : t.mem.read64 (b.scratch.base + 24#64) =
    BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1))
  previous : ∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
    t.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
      (Hkdf.block prk.bytes info.bytes iteration)[i.val]!.toBitVec
  payload : ∀ i : Fin info.bytes.size,
    t.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) = info.bytes[i.val]!.toBitVec
  counter : t.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) =
    (UInt8.ofNat (iteration + 1)).toBitVec

theorem ipad_byte (prk : ByteList) (i : Fin 64) :
    (hmacKey prk)[i.val].toBitVec ^^^ Hmac.IPAD.toBitVec =
      (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[i.val]!.toBitVec := by
  rw [← pack_hmacKey]
  have fits : i.val < (EthLib.Base.packBytes (hmacKey prk)).size := by
    change i.val < (hmacKey prk).toArray.size
    simpa only [Vector.size_toArray] using i.isLt
  rw [getElem!_pos _ _ (by rw [Hmac.xorPad_size]; exact fits), Hmac.xorPad_getElem fits]
  rfl

theorem ExpandLocalMemory.write_pad {base s b prk info length before code iteration}
    (c : ExpandLocalMemory base s b prk info length code) (room : ExpandRoom b info length)
    (grants : GrantsPreserved s.mem before.mem)
    (loaded : (expandProgram base).CodeLoaded before.mem) (args : PadArguments base b s before prk info length iteration) :
    ∃ out obs, ProfileExpandLocal base before obs out ∧ obs.length = 16 ∧
      out.pc = routineAddress base expand + 0x180#64 ∧ out.sp = localStack s ∧ out.status = .Running ∧
      (∀ i : Fin 10, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
        before.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val)))) ∧
      EncodedByteList out.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info iteration b.scratch.bytes) ∧
      MemoryFrame (regionSlice b.scratch (if iteration = 0 then 64 else 32) 64).Contains before.mem out.mem ∧
      obs = rangeEvents expand 0x140 16 before ∧ runRange expand 0x140 16 before = some out := by
  let start := if iteration = 0 then 64 else 32
  let pad := regionSlice b.scratch start 64
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have fits : start + 64 ≤ b.scratch.bytes := by dsimp [start]; split <;> omega
  have padValid : pad.Valid := regionSlice_valid _ _ _ c.valid.scratch fits
  have padInside (p : Addr) : pad.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch fits p
  have pointer : before.readReg64 .x8 = pad.base := args.pointer
  have read (i : Fin 8) :
      before.mem.canRead (before.readReg64 PadSite.hkdf.source + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change before.mem.canRead (before.readReg64 .x12 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [args.keyPointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grants.read _ _ (c.local_read (96 + 8 * i.val) 8 (by have := i.isLt; omega))
  have write (i : Fin 8) :
      before.mem.canWrite (before.readReg64 .x8 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [pointer, grants.write]
    change s.mem.canWrite (b.scratch.base + BitVec.ofNat 64 start + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ b.scratch c.valid.scratch c.scratchWrite _ 8 (by have := i.isLt; omega)
  have keyInside (i : Fin 64) : b.stack.Contains (localStack s + 96#64 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.local_contains _ (by have := i.isLt; omega)
  have noOverlap (i : Fin 64) :
      64 ≤ (before.readReg64 PadSite.hkdf.source + BitVec.ofNat 64 i.val - before.readReg64 .x8).toNat := by
    change 64 ≤ (before.readReg64 .x12 + BitVec.ofNat 64 i.val - before.readReg64 .x8).toNat
    rw [args.keyPointer, pointer]
    exact caller_outside_delta pad padValid _
      (fun hit => c.valid.stackScratch _ ⟨keyInside i, padInside _ hit⟩)
  obtain ⟨out, ran, payload, frame, sp, live, pc, _⟩ := pad_bytes before .hkdf read write noOverlap
  have code : runRange expand 0x140 16 before = some out := ran
  have step := profile_expand_range args.pc (by decide) loaded
    (by decide +kernel) code (live.trans args.live)
  have outPC : out.pc = routineAddress base expand + 0x180#64 := by
    rw [pc, args.pc, BitVec.add_assoc]
    rfl
  have remain : MemoryFrame pad.Contains before.mem out.mem :=
    fun p off => frame p (by rw [pointer]; exact caller_outside_delta pad padValid p off)
  have paddedAt (i : Fin 64) :
      out.mem.read8 (b.scratch.base + 8#64 + BitVec.ofNat 64 (if iteration = 0 then 56 else 24) +
        BitVec.ofNat 64 i.val) = (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[i.val]!.toBitVec := by
    have actual := payload i
    simp only [PadSite.source, PadSite.mask, args.mask, args.keyPointer, pointer, args.key] at actual
    have lane : (0x3636363636363636#64).extractLsb' (8 * (i.val % 8)) 8 = Hmac.IPAD.toBitVec := by
      have constant : ∀ j : Fin 8, (0x3636363636363636#64).extractLsb' (8 * j.val) 8 = Hmac.IPAD.toBitVec :=
        by decide +kernel
      exact constant ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    rw [lane, ipad_byte] at actual
    have address : pad.base = b.scratch.base + 8#64 + BitVec.ofNat 64 (if iteration = 0 then 56 else 24) := by
      change b.scratch.base + BitVec.ofNat 64 start = _
      rw [BitVec.add_assoc]
      unfold start
      split <;> rfl
    simpa only [address] using actual
  have word (off : Nat) (safe : off + 8 ≤ 32) :
      out.mem.read64 (b.scratch.base + BitVec.ofNat 64 off) =
        before.mem.read64 (b.scratch.base + BitVec.ofNat 64 off) := by
    have region : (regionSlice b.scratch off 8).Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
    have keep := remain.read_word (regionSlice b.scratch off 8) region (fun p on disallow =>
      regionSlices_disjoint _ _ _ _ _ c.valid.scratch (by dsimp [start]; split <;> omega) fits p ⟨on, disallow⟩)
      0 (by change 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using keep
  have outsideLater (offset : Nat) (minAddr : start + 64 ≤ offset) (bound : offset < b.scratch.bytes) :
      ¬ pad.Contains (b.scratch.base + BitVec.ofNat 64 offset) := by
    intro contained
    have one : (regionSlice b.scratch offset 1).Contains (b.scratch.base + BitVec.ofNat 64 offset) := by
      have valid := regionSlice_valid b.scratch offset 1 c.valid.scratch (by omega)
      simpa only [regionSlice, BitVec.add_zero] using (caller_region_contains_offset _ valid 0 (by change 0 < 1; decide))
    exact regionSlices_disjoint _ _ _ _ _ c.valid.scratch minAddr (by omega) _ ⟨contained, one⟩
  refine ⟨out, _, step.1, step.2, outPC, sp.trans args.sp, live.trans args.live, ?_, ?_, remain, rfl, code⟩
  · intro i
    have hi := i.isLt
    have not9 : BitVec.ofNat 5 (19 + i.val) ≠ 9#5 := by
      intro e
      have h := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 + i.val < 2^5)] at h
      change 19 + i.val = 9 at h
      omega
    have not10 : BitVec.ofNat 5 (19 + i.val) ≠ 10#5 := by
      intro e
      have h := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 + i.val < 2^5)] at h
      change 19 + i.val = 10 at h
      omega
    exact pad_preserves_gpr (site := .hkdf) read write ran _ not9 not10
  · apply encoded_hkdf_inner _ _ _ _ _ _
    · simpa only [BitVec.add_assoc] using (word 8 (by decide)).trans args.size
    · simpa only [BitVec.add_assoc] using (word 16 (by decide)).trans args.offset
    · simpa only [BitVec.add_assoc] using (word 24 (by decide)).trans args.count
    · exact paddedAt
    · intro i
      have late : iteration ≠ 0 := by
        intro first
        have h := i.isLt
        change i.val < (Hkdf.block prk.bytes info.bytes iteration).size at h
        simp [first, Hkdf.block] at h
      have below : i.val < 32 := by
        have h := i.isLt
        simp only [previous_size, if_neg late] at h
        exact h
      have off := outsideLater (96 + i.val) (by simp [start, late]) (by omega)
      have same := remain.read8 off
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
      rw [show b.scratch.base + 8#64 + 88#64 = b.scratch.base + 96#64 from by rw [BitVec.add_assoc]; rfl]
      exact same.trans (args.previous i)
    · intro i
      have off := outsideLater (128 + i.val) (by dsimp [start]; split <;> omega) (by have := i.isLt; omega)
      have same := remain.read8 off
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
      rw [show b.scratch.base + 8#64 + 120#64 = b.scratch.base + 128#64 from by rw [BitVec.add_assoc]; rfl]
      exact same.trans (args.payload i)
    · have off := outsideLater (128 + info.bytes.size) (by dsimp [start]; split <;> omega) (by omega)
      have same := remain.read8 off
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
      rw [show b.scratch.base + 8#64 + 120#64 = b.scratch.base + 128#64 from by rw [BitVec.add_assoc]; rfl]
      exact same.trans args.counter

theorem ExpandCall.write_pad {base s b prk info length before events iteration}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base s events before) (args : PadArguments base b s before prk info length iteration) :
    ∃ out obs, LinkedExecution base before obs out ∧ obs.length = 16 ∧
      out.pc = routineAddress base expand + 0x180#64 ∧ out.sp = localStack s ∧ out.status = .Running ∧
      (∀ i : Fin 10, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
        before.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val)))) ∧
      EncodedByteList out.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info iteration b.scratch.bytes) ∧
      MemoryFrame (regionSlice b.scratch (if iteration = 0 then 64 else 32) 64).Contains before.mem out.mem ∧
      obs = rangeEvents expand 0x140 16 before ∧ runRange expand 0x140 16 before = some out := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.write_pad room prior.grants (prior.keeps_code _ c.executable) args
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
