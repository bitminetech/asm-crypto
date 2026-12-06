import Proofs.AES128GCMAE.RISCVInitialValues
import Proofs.AES128GCMAE.RISCVCiphertextRun
import Proofs.AES128CTR.CounterEncoding

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_byte read64_eq_of_cells)
open Crypto.AES128CTR (blockInWords readCounter readCounter_block schedulePlanes_block)
open Crypto.AES128CTR.RISCV64 (readPlanesAt mixLaneAddress CtrXorSchedule ctrStackRegion)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (aes128Expand gcmJ0 gcmRequired)
open EthLib.Cryptography.Aes (cipher inc)
open EthLib.Base.ByteOrder (toBE)

theorem block_words (s : CPU) (p : Addr) (block : Fin 4) :
    blockInWords (readPlanesAt s p) block = blockAt s.mem (p + BitVec.ofNat 64 (16 * block.val)) := by
  apply Vector.ext
  intro i bound
  let lane := 16 * block.val + i
  let byte : Fin 8 := ⟨lane % 8, Nat.mod_lt _ (by decide)⟩
  have index : 8 * (lane / 8) + lane % 8 = 16 * block.val + i := by dsimp [lane]; omega
  simp only [blockInWords, blockAt, Vector.getElem_ofFn, readPlanesAt, mixLaneAddress]
  congr 1
  rw [show (s.mem.read64 (p + BitVec.ofNat 64 (8 * (lane / 8)))).extractLsb' (8 * (lane % 8)) 8 =
      s.mem.read8 (p + BitVec.ofNat 64 (8 * (lane / 8)) + BitVec.ofNat 64 (lane % 8)) from
    read64_byte s.mem _ byte]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, index, BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem initial_cipher_cell {base : Addr} (call : Invocation base) {s out : CPU}
    (placed : PlacedInitialCipher call s) (correct : InitialCipherResult call s out) (off len : Nat)
    (layout : off + len ≤ 704 ∨ 768 ≤ off) (fit : off + len ≤ 928) (p : Addr)
    (inside : (workSlot call.cpu off len).Contains p) : out.mem.cells p = s.mem.cells p := by
  obtain ⟨stack, data, _⟩ := first_cipher_regions call placed
  rw [work_slot_position] at inside
  apply correct.frame p
  · rw [stack]
    exact fun hit => regionSlices_disjoint _ 240 432 (672 + off) len call.stackAccess.valid
      (by omega) (by change 672 + off + len ≤ 1600; omega) p ⟨hit, inside⟩
  · rw [data]
    exact fun hit => layout.elim
      (fun lower => regionSlices_disjoint _ (672 + off) len 1376 64 call.stackAccess.valid
        (by omega) (by change 1376 + 64 ≤ 1600; decide) p ⟨inside, hit⟩)
      (fun upper => regionSlices_disjoint _ 1376 64 (672 + off) len call.stackAccess.valid
        (by omega) (by change 672 + off + len ≤ 1600; omega) p ⟨hit, inside⟩)

theorem initial_cipher_keeps_block {base : Addr} (call : Invocation base) {s out : CPU}
    (placed : PlacedInitialCipher call s) (correct : InitialCipherResult call s out) (off : Nat)
    (after : 768 ≤ off) (fit : off + 16 ≤ 928) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i
  exact initial_cipher_cell call placed correct off 16 (.inr after) fit _
    (workspace_offset call off 16 i.val fit i.isLt)

theorem ciphertext_keys {base : Addr} (call : Invocation base) {entry expanded first encrypted target : CPU}
    (expansion : ExpansionResult call entry expanded) (ready : PlacedInitialCipher call first)
    (eq : first = Crypto.AES128CTR.RISCV64.runDecoded initialArgs expanded)
    (ciphered : InitialCipherResult call first encrypted) (placed : PlacedCiphertext call target)
    (memory : target.mem = encrypted.mem) : CtrXorSchedule target (aes128Expand call.key) := by
  intro r b
  have keys : readPlanesAt target (target.reg 10#5 + BitVec.ofNat 64 (64 * r.val)) =
      Crypto.AES128CTR.RISCV64.encrypt4Keys first r := by
    rw [placed.keys]
    change readPlanesAt target (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val)) =
      readPlanesAt first (first.reg 10#5 + BitVec.ofNat 64 (64 * r.val))
    rw [ready.keys]
    funext i
    unfold readPlanesAt
    apply read64_eq_of_cells
    intro j
    rw [memory]
    apply initial_cipher_cell call ready ciphered 0 704 (by decide) (by decide)
    have bounded : 64 * r.val + 8 * i.val + j.val < 704 := by
      have := r.isLt
      have := i.isLt
      have := j.isLt
      omega
    have cell := workspace_offset call 0 704 (64 * r.val + 8 * i.val + j.val) (by decide) bounded
    simpa only [mixLaneAddress, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using cell
  rw [keys, eq, initialized_schedule call expansion r]
  exact schedulePlanes_block call.key r b

theorem ctr_keeps_block {base : Addr} (call : Invocation base) {s out : CPU}
    (placed : PlacedCiphertext call s) (correct : CiphertextResult call s out) (off : Nat) (fit : off + 16 ≤ 928)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i
  have inside := workspace_offset call off 16 i fit i.isLt
  apply correct.frame
  · rw [ciphertext_stack call placed, work_slot_position] at *
    exact fun hit => regionSlices_disjoint _ 64 608 _ 16 call.stackAccess.valid (by omega)
      (by change 672 + off + 16 ≤ 1600; omega) _ ⟨hit, inside⟩
  · exact fun hit => call.stackOutput _ ⟨(work_slot_geometry call off 16 fit).2 _ inside,
      (ciphertext_payload_geometry call room).2 _ hit⟩

end Crypto.AES128GCMAE.RISCV64
