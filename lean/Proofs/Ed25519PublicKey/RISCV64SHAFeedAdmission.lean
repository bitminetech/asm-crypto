import Models.SHA512BlocksImage
import Proofs.Ed25519PublicKey.RISCV64SHARoundsAdmission
import Proofs.SHA512Block.RISCV64FeedForwardSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

private theorem feedWord_data (s : CPU) (i : Nat) :
    dataEvents (feedWord i) s = [.read (s.reg 10#5 + wordOffset i) .double,
      .write (s.reg 10#5 + wordOffset i) .double] := by
  let beforeStore := execute ((feedWord i).take 2) s
  have address : beforeStore.reg 10#5 = s.reg 10#5 :=
    execute_keeps_register ((feedWord i).take 2) s 10#5 rfl
  change [Access.read (s.reg 10#5 + wordOffset i) .double,
    .write (beforeStore.reg 10#5 + wordOffset i) .double] = _
  rw [address]

private theorem feedWords_data (s : CPU) (n : Nat) (bound : n ≤ 8) (a : Access)
    (present : a ∈ dataEvents (feedWords n) s) :
    ∃ j < n, a = .read (s.reg 10#5 + wordOffset j) .double ∨ a = .write (s.reg 10#5 + wordOffset j) .double := by
  induction n with
  | zero => cases present
  | succ n ih =>
    simp only [feedWords, dataEvents_append, List.mem_append] at present
    rcases present with before | last
    · obtain ⟨j, fit, eq⟩ := ih (by omega) before
      exact ⟨j, by omega, eq⟩
    · rw [feedWord_data] at last
      simp only [List.mem_cons, List.not_mem_nil, or_false] at last
      have keep (j : Fin 9) : ((feedWords j.val).all (preservesReg 10#5)) = true := by
        revert j
        decide +kernel
      rw [run_reg_kept 10#5 (feedWords n) s (keep ⟨n, by omega⟩)] at last
      exact ⟨n, by omega, last⟩

structure SHAFeedMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 1392#64
  even : s.pc.toNat % 2 = 0
  hashRAM : RAMWindow (s.reg 10#5) 64
  hashAligned : (s.reg 10#5).toNat % 8 = 0
  hashRead : ∀ j < 8, s.mem.canRead (s.reg 10#5 + wordOffset j) 8 = true
  hashWrite : ∀ j < 8, s.mem.canWrite (s.reg 10#5 + wordOffset j) 8 = true

set_option maxRecDepth 8192 in
theorem seedSHAFeed_fromMemory {base : Addr} {s : CPU} (entry : SHAFeedMemory base s) :
    SegmentAccess feedForwardImage (feedWords 8) s (execute (feedWords 8) s) := by
  have split : image.take 394 ++ feedForwardImage ++ image.drop 418 = image := by decide +kernel
  have grants (a : Access) (present : a ∈ dataEvents (feedWords 8) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    obtain ⟨i, fit, eq⟩ := feedWords_data s 8 (by decide) a present
    have even : (wordOffset i).toNat % 8 = 0 := by
      rw [wordOffset, BitVec.toNat_ofNat]
      omega
    have aligned := aligned_add _ _ entry.hashAligned even
    have ram := entry.hashRAM.offset (k := 8 * i) (size := 8) (by omega) (by decide)
    rcases eq with rfl | rfl
    · simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨aligned, entry.hashRead i fit⟩, ram⟩
    · simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨aligned, entry.hashWrite i fit⟩, ram⟩
  exact segmentFromLoadedText base (image.take 394) feedForwardImage (image.drop 418) (feedWords 8)
    entry.pc entry.even (by rw [split]; exact entry.text.loaded) 1540 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grants a h).1) (fun a h => (grants a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
