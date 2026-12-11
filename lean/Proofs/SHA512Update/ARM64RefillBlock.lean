import Proofs.SHA512Update.ARM64FullRefill

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512OneShot.ARM64 (CopyGrants)
open Crypto.ARM64.Imported (read8_of_cell)

theorem refill_block_bytes (s : Arm64.State) (n : Nat)
    (copy : CopyGrants (refillStarted s) n)
    (complete : (s.readReg64 .x22).toNat + n = 128) (j : Fin 128) :
    let buffer := s.readReg64 .x19 + 72#64
    (refillRouted s n).mem.read8 (buffer + BitVec.ofNat 64 j.val) =
      if j.val < (s.readReg64 .x22).toNat then s.mem.read8 (buffer + BitVec.ofNat 64 j.val)
      else s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 (j.val - (s.readReg64 .x22).toNat)) := by
  let buffer := s.readReg64 .x19 + 72#64
  let fill := s.readReg64 .x22
  change fill.toNat + n = 128 at complete
  have view := refill_view s n copy
  change (refillRouted s n).mem.read8 (buffer + BitVec.ofNat 64 j.val) = _
  split
  next prefixByte =>
    apply read8_of_cell
    apply view.outside
    change n ≤ (buffer + BitVec.ofNat 64 j.val - (buffer + fill)).toNat
    change j.val < fill.toNat at prefixByte
    have delta : buffer + BitVec.ofNat 64 j.val - (buffer + fill) = BitVec.ofNat 64 j.val - fill := by
      rw [← BitVec.sub_sub, BitVec.add_comm buffer, BitVec.add_sub_cancel]
    rw [delta]
    have wrap : (BitVec.ofNat 64 j.val - fill).toNat = 2^64 + j.val - fill.toNat := by
      have jSmall : j.val < 2^64 := by have := j.isLt; omega
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jSmall]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [wrap]
    omega
  next payloadByte =>
    change ¬ j.val < fill.toNat at payloadByte
    let i : Fin n := ⟨j.val - fill.toNat, by have := j.isLt; omega⟩
    have join : fill + BitVec.ofNat 64 i.val = BitVec.ofNat 64 j.val := by
      conv_lhs => lhs; exact (BitVec.ofNat_toNat 64 fill).symm
      rw [← BitVec.ofNat_add]
      congr 1
      dsimp only [i]
      omega
    have moved := view.bytes i
    change (refillRouted s n).mem.read8 (buffer + fill + BitVec.ofNat 64 i.val) = _ at moved
    rw [BitVec.add_assoc, join] at moved
    exact moved

open Crypto.SHA512Blocks.ARM64 (snapshot snapshot_data addresses)

theorem refill_snapshot_bytes {base : Word} {s : Arm64.State} {n : Nat}
    (place : FullRefillPlacement base s n) (fill : (s.readReg64 .x22).toNat < 128)
    (j : Fin 128) :
    let c := BufferSite.refill.enter (refillRouted s n)
    ((snapshot c 1#64).data[j.val]).toBitVec =
      if j.val < (s.readReg64 .x22).toNat then
        s.mem.read8 (s.readReg64 .x19 + 72#64 + BitVec.ofNat 64 j.val)
      else s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 (j.val - (s.readReg64 .x22).toNat)) := by
  let g := refillRouted s n
  let c := BufferSite.refill.enter g
  have view := refill_view s n place.copy
  have taken := refill_gate_effect (refillCopied s n)
  have filled : g.readReg64 .x22 = (refillCopied s n).readReg64 .x22 := by
    unfold Arm64.State.readReg64
    rw [show g.regs = _ from taken.2.1, show g.sp = _ from taken.2.2.1]
  have used : 128 ≤ (g.readReg64 .x22).toNat := by rw [filled]; exact place.complete
  have length : (copyAmount s).toNat = n := by
    rw [view.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := place.copy.fits; omega)]
  have space : (128#64 - s.readReg64 .x22).toNat = 128 - (s.readReg64 .x22).toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.le_of_lt fill)
  have fits : n ≤ 128 - (s.readReg64 .x22).toNat := by
    rw [← length]
    unfold copyAmount
    dsimp only
    split <;> (rw [space] at * <;> omega)
  have sum : (g.readReg64 .x22).toNat = (s.readReg64 .x22).toNat + n := by
    rw [show g.readReg64 .x22 = _ from view.filled, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega)]
  have full : (s.readReg64 .x22).toNat + n = 128 := by omega
  have pc : g.pc = (g.pc - 124#64) + BitVec.ofNat 64 BufferSite.refill.offset := by
    change g.pc = (g.pc - 124#64) + 124#64
    rw [BitVec.sub_add_cancel]
  have enter := BufferSite.refill.enter_effect g pc
  have snap := snapshot_data c 1#64 j
  have addr : (addresses c).data = c.readReg64 .x1 := rfl
  rw [addr, show c.readReg64 .x1 = _ from enter.data, show c.mem = g.mem from enter.memory,
    show g.readReg64 .x19 = _ from view.context] at snap
  exact snap.trans (refill_block_bytes s n place.copy full j)

end Crypto.SHA512Update.ARM64
