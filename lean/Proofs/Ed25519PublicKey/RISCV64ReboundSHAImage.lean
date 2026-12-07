import Proofs.Ed25519PublicKey.RISCV64ReboundSHAStatic

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.SHA512CallerRebindImage.RISCV64 (entry init update final)
open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Blocks.RISCV64.Caller (LinkedImage instructionSections)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)

private theorem rootImageValid (s : CPU) (rom : RootSHAImageMemory s) : (reboundRVImage s).Valid :=
  rom.ram.noWrap

private theorem imageByte (s : CPU) (rom : RootSHAImageMemory s) (off : Nat) (within : off < 3032) :
    (reboundRVImage s).Contains (s.pc - 3040#64 + BitVec.ofNat 64 off) :=
  caller_region_contains_offset _ (rootImageValid s rom) off within

private theorem fetchBytesInImage {base : Addr} {m n : Arm64.Memory}
    (agree : ∀ j < 3032, n.cells (base + BitVec.ofNat 64 j) = m.cells (base + BitVec.ofNat 64 j))
    (off : Nat) (fit : off + 2 ≤ 3032) :
    n.read16 (base + BitVec.ofNat 64 off) = m.read16 (base + BitVec.ofNat 64 off) := by
  have low := read8_of_cell _ (agree off (by omega))
  have high := read8_of_cell _ (agree (off + 1) (by omega))
  unfold Arm64.Memory.read16
  simp only [BitVec.add_zero, low]
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add]
  rw [high]

set_option maxRecDepth 8192 in
private theorem sameSHAImage {base : Addr} {s t : CPU}
    (source : LinkedImage base s)
    (agree : ∀ j < 3032, t.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j)) :
    LinkedImage base t := by
  have code {img : List (Array UInt8)} (off : Nat)
      (fits : off + byteLength img ≤ 3032) (b : loaded img (base + BitVec.ofNat 64 off) s) :
      loaded img (base + BitVec.ofNat 64 off) t := by
    intro j bound
    have same := agree (off + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (b j bound)
  have suffix (off n : Nat) (fits : off + n + 2 ≤ 3032) :
      t.mem.read16 (base + BitVec.ofNat 64 off + BitVec.ofNat 64 n) =
        s.mem.read16 (base + BitVec.ofNat 64 off + BitVec.ofNat 64 n) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fetchBytesInImage agree (off + n) fits
  have word (off : Nat) (fits : off + 8 ≤ 3032) :
      t.mem.read64 (base + BitVec.ofNat 64 off) = s.mem.read64 (base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact agree (off + j.val) (by have := j.isLt; omega)
  refine ⟨?_, code 96 (by decide +kernel) source.initCode, code 176 (by decide +kernel) source.updateCode,
    code 464 (by decide +kernel) source.finalCode, code 784 (by decide +kernel) source.blocksCode,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have z (u : CPU) : base + BitVec.ofNat 64 0 = base := BitVec.add_zero _
    exact z t ▸ code 0 (by decide +kernel) ((z s).symm ▸ source.entryCode)
  · have line := suffix 0 (byteLength entry) (by decide +kernel)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at line
    exact line.trans source.entryFetch
  · exact (suffix 96 (byteLength init) (by decide +kernel)).trans source.initFetch
  · exact (suffix 176 (byteLength update) (by decide +kernel)).trans source.updateFetch
  · exact (suffix 464 (byteLength final) (by decide +kernel)).trans source.finalFetch
  · exact (suffix 784 (byteLength Crypto.SHA512Blocks.Image.RISCV64) (by decide +kernel)).trans source.blocksFetch
  · intro i
    rw [wordOffset, BitVec.add_assoc, ← show BitVec.ofNat 64 2968 = 2968#64 from rfl, ← BitVec.ofNat_add]
    exact (word _ (by have := i.isLt; omega)).trans (by simpa [wordOffset, BitVec.ofNat_add, BitVec.add_assoc] using source.initial i)
  · intro i
    rw [wordOffset, BitVec.add_assoc, ← show BitVec.ofNat 64 2328 = 2328#64 from rfl, ← BitVec.ofNat_add]
    exact (word _ (by have := i.isLt; omega)).trans (by simpa [wordOffset, BitVec.ofNat_add, BitVec.add_assoc] using source.constants i)

theorem reboundSHAImage_follows {s t : CPU} {P : Addr → Prop} {es}
    (rom : RootSHAImageMemory s) (prior : BorrowedSailTrace P s es t) :
    LinkedImage (s.pc - 3040#64) t := by
  apply sameSHAImage rom.text
  intro j h
  let p := s.pc - 3040#64 + BitVec.ofNat 64 j
  apply prior.keepsUnwritable p
  rw [rom.fetch p (imageByte s rom j h)]
  simp

end Crypto.Ed25519.PublicKey.RISCV64
