import Proofs.SHA512Block.RISCV64BlockCore
import Models.SHA512BlocksImage
import Proofs.Ed25519PublicKey.RISCV64SHAParserFootprint

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff)

private abbrev image := Crypto.SHA512Blocks.Image.RISCV64

structure SHAParserMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 1540 s
  pc : s.pc = base + 66#64
  even : s.pc.toNat % 2 = 0
  count : s.reg 28#5 = 16#64
  layout : InitialScheduleLayout s
  aligned : (s.reg 25#5).toNat % 8 = 0
  source : RAMWindow (s.reg 11#5) 128
  target : RAMWindow (s.reg 25#5) 128
  read : ∀ j < 128, s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 j) 1 = true
  write : ∀ j < 128, s.mem.canWrite (s.reg 25#5 + BitVec.ofNat 64 j) 1 = true

set_option maxRecDepth 8192 in
theorem seedSHAParser_fromMemory {base : Addr} {s : CPU} (entry : SHAParserMemory base s) :
    SegmentAccess inputLoopImage (inputBlockOps 16) s (blockParsed s) := by
  have split : image.take 18 ++ inputLoopImage ++ image.drop 30 = image := by decide +kernel
  have grants (a : Access) (present : a ∈ dataEvents (inputBlockOps 16) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rcases shaParser_dataBounds s entry.layout entry.count 16 (by decide) a present with read | write
    · obtain ⟨j, fit, rfl⟩ := read
      exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one] using entry.read j fit,
        entry.source.offset (k := j) (size := 1) (by omega) (by decide)⟩
    · obtain ⟨j, fit, rfl⟩ := write
      have even : (wordOffset j).toNat % 8 = 0 := by
        rw [wordOffset, BitVec.toNat_ofNat]
        omega
      simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨aligned_add _ _ entry.aligned even, ?_⟩,
        entry.target.offset (k := 8 * j) (size := 8) (by omega) (by decide)⟩
      apply (allPerm_true_iff _ _ _ _).mpr
      intro k small
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      have byte := (allPerm_true_iff _ _ _ _).mp (entry.write (8 * j + k) (by omega)) 0 (by decide)
      simpa using byte
  have parse := segmentFromLoadedText base (image.take 18) inputLoopImage (image.drop 30)
    (inputBlockOps 16) entry.pc entry.even (by rw [split]; exact entry.text.loaded) 1540 entry.text.ram entry.text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)
  change SegmentAccess inputLoopImage (inputBlockOps 16) s (loadWords s 16)
  rw [← inputBlock_exec s 16]
  exact parse

end Crypto.Ed25519.PublicKey.RISCV64
