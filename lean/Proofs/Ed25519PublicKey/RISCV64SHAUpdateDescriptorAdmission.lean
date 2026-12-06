import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateSave
import Proofs.Ed25519PublicKey.RISCV64SHAUpdateFootprint

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

structure SHAUpdateDescriptorMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base 208 s
  pc : s.pc = base + 28#64
  even : s.pc.toNat % 2 = 0
  readOffset : (Access.read (s.reg 11#5 + 8#64) .double).permitted s.mem = true
  readLength : (Access.read (s.reg 11#5 + 16#64) .double).permitted s.mem = true
  readCount : (Access.read (s.reg 10#5 + 64#64) .double).permitted s.mem = true
  writeCount : (Access.write (s.reg 10#5 + 64#64) .double).permitted s.mem = true
  offsetRAM : RAMWindow (s.reg 11#5 + 8#64) 8
  lengthRAM : RAMWindow (s.reg 11#5 + 16#64) 8
  countRAM : RAMWindow (s.reg 10#5 + 64#64) 8

set_option maxRecDepth 8192 in
theorem seedUpdateDescriptor_fromMemory {base : Addr} {s : CPU} (entry : SHAUpdateDescriptorMemory base s) :
    SegmentAccess seedUpdateInitialImage seedUpdateInitial s (seedUpdateBeforeBlocks s) := by
  have split : image.take 14 ++ seedUpdateInitialImage ++ image.drop 23 = image := by decide +kernel
  have data (a : Access) (present : a ∈ dataEvents seedUpdateInitial s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [seedUpdateInitial_dataEvents] at present
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · exact ⟨entry.readOffset, entry.offsetRAM⟩
    · exact ⟨entry.readLength, entry.lengthRAM⟩
    · exact ⟨entry.readCount, entry.countRAM⟩
    · exact ⟨entry.writeCount, entry.countRAM⟩
  exact segmentFromLoadedText base (image.take 14) seedUpdateInitialImage (image.drop 23)
    seedUpdateInitial entry.pc entry.even (by rw [split]; exact entry.text.loaded) 208
    entry.text.ram entry.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (data a h).1) (fun a h => (data a h).2)

end Crypto.Ed25519.PublicKey.RISCV64
