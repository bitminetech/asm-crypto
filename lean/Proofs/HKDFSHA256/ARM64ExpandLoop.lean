import Proofs.HKDFSHA256.ARM64ExpandReturn
import Proofs.HKDFSHA256.ARM64ExpandIteration
import Proofs.HKDFSHA256.ARM64ExpandInner
import Proofs.HMACSHA256.ARM64CopyLoop
import Proofs.HMACSHA256.ARM64Pad

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution frameMem routineAddress)
open EthLib.Cryptography.Hash

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure LoopInvariant (base : Addr) (b : ExpandBuffers) (s atHead : Arm64.State)
    (prk info : ByteList) (length iteration : Nat) : Prop where
  pc : atHead.pc = routineAddress base expand + 0xe8#64
  sp : atHead.sp = localStack s
  live : atHead.status = .Running
  parameters : ExpandParameters b atHead length
  counter : atHead.readReg64 .x24 = BitVec.ofNat 64 (iteration + 1)
  infoLength : atHead.readReg64 .x25 = BitVec.ofNat 64 info.bytes.size
  produced : atHead.readReg64 .x26 = BitVec.ofNat 64 (32 * iteration)
  outputPtr : atHead.readReg64 .x27 = b.output.base + 24#64
  ipad : atHead.readReg64 .x28 = 0x3636363636363636#64
  infoAt : ∀ i : Fin info.bytes.size, atHead.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  keyAt : ∀ i : Fin 64, atHead.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) =
    (hmacKey prk)[i.val].toBitVec
  previousAt : ∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
    atHead.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val) =
      (Hkdf.block prk.bytes info.bytes iteration)[i.val]!.toBitVec
  innerSize : atHead.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  outputSize : atHead.mem.read64 b.output.base = BitVec.ofNat 64 b.output.bytes
  outputOffset : atHead.mem.read64 (b.output.base + 8#64) = 24#64
  outputCount : atHead.mem.read64 (b.output.base + 16#64) = BitVec.ofNat 64 length
  outputAt : ∀ i : Fin (hkdfPrefix prk.bytes info.bytes length iteration).size,
    atHead.mem.read8 (b.output.base + 24#64 + BitVec.ofNat 64 i.val) =
      (hkdfPrefix prk.bytes info.bytes length iteration)[i.val]!.toBitVec
  spills : ∀ p, (savedFrame s).Contains p → atHead.mem.cells p = (frameMem s 192#64).cells p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → atHead.mem.cells p = s.mem.cells p
  scratchInner : ∀ prev, iteration = prev + 1 →
    Crypto.HMACSHA256.EncodedByteList atHead.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info prev b.scratch.bytes)
  zeroFrame : iteration = 0 →
    ∀ p, ¬ b.stack.Contains p → ¬ (regionSlice b.scratch 8 8).Contains p →
      ¬ (regionSlice b.scratch 128 info.bytes.size).Contains p → ¬ (expandOutputWritten b length).Contains p →
      atHead.mem.cells p = s.mem.cells p

structure ExpandRoom (b : ExpandBuffers) (info : ByteList) (length : Nat) : Prop where
  lengthBound : length ≤ hkdfMaxLength
  scratch : hkdfExpandScratchRequired info ≤ b.scratch.bytes
  output : hkdfExpandOutputRequired length ≤ b.output.bytes

theorem expand_room_of_success {b prk info length} (ok : expandStatus b prk info length = 0) :
    ExpandRoom b info length := by
  unfold expandStatus hkdfExpand at ok
  split at ok
  · contradiction
  next notLong =>
    split at ok
    · contradiction
    next capacities =>
      exact ⟨Nat.le_of_not_gt notLong, Nat.le_of_not_gt (fun short => capacities (.inl short)),
        Nat.le_of_not_gt (fun short => capacities (.inr short))⟩

theorem LoopInvariant.finished_output {base b s atHead prk info length iteration}
    (inv : LoopInvariant base b s atHead prk info length iteration) (complete : iteration = hkdfBlockCount length) :
    EncodedByteList atHead.mem b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩ := by
  apply encoded_hkdf_output _ _ _ _ _ _ inv.outputSize inv.outputOffset inv.outputCount
  intro i
  have prefixEq := (congrArg (hkdfPrefix prk.bytes info.bytes length) complete).trans
    (hkdfPrefix_complete prk.bytes info.bytes length)
  have index : i.val < (hkdfPrefix prk.bytes info.bytes length iteration).size := by
    rw [prefixEq, hkdfExpandBytes_size]
    exact i.isLt
  have value := inv.outputAt ⟨i.val, index⟩
  change atHead.mem.read8 (b.output.base + 24#64 + BitVec.ofNat 64 i.val) = _ at value
  exact value.trans (congrArg (fun a : ByteArray => a[i.val]!.toBitVec) prefixEq)

theorem LoopInvariant.guard_path {base b s atHead prk info length iteration}
    (inv : LoopInvariant base b s atHead prk info length iteration) (room : ExpandRoom b info length)
    (within : iteration ≤ hkdfBlockCount length) :
    (loopGuard atHead).pc = routineAddress base expand +
      (if iteration < hkdfBlockCount length then 0xf0#64 else 0x1e0#64) := by
  have countBound := hkdfBlockCount_bound length room.lengthBound
  have bound := room.lengthBound
  change length ≤ 8160 at bound
  change atHead.pc + (if (atHead.readReg64 .x23).toNat ≤ (atHead.readReg64 .x26).toNat
    then 248#64 else 8#64) = _
  rw [inv.pc, inv.parameters.length, inv.produced, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : length < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 32 * iteration < 2 ^ 64)]
  by_cases more : iteration < hkdfBlockCount length
  · have room := (hkdfMoreBlocks length iteration).mpr more
    simp [more, Nat.not_le.mpr room, BitVec.add_assoc]
  · have done : length ≤ 32 * iteration := Nat.le_of_not_gt (fun h => more ((hkdfMoreBlocks length iteration).mp h))
    simp [more, done, BitVec.add_assoc]

end Crypto.HKDFSHA256.ARM64
