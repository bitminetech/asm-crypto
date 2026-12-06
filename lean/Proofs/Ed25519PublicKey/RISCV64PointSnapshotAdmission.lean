import Proofs.Ed25519PublicKey.RISCV64PointMulEntryAdmission
import Proofs.Ed25519PublicKey.RISCV64PointFieldMemory

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Width InRegion)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

set_option maxRecDepth 8192 in
theorem pointSnapshot_fromMemory {s : CPU} {base : Addr} {extent : Nat}
    (source : Reg) (notTemp : source ≠ 5#5) (offset : Nat)
    (leading image trailing : List (Array UInt8))
    (text : CallerText (leading ++ image ++ trailing) base extent s)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength leading))
    (even : s.pc.toNat % 2 = 0)
    (padding : byteLength leading + byteLength image + 2 ≤ extent)
    (packed : ∀ parcel ∈ image, ChunkPacked parcel)
    (read : PointByteArea s (s.reg source) 128)
    (write : PointByteArea s (s.reg 2#5 + BitVec.ofNat 64 offset) 128) :
    SegmentAccess image (snapshotCode source offset 16) s (execute (snapshotCode source offset 16) s) := by
  have permitted (a : Access) (present : a ∈ dataEvents (snapshotCode source offset 16) s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    obtain ⟨i, fit, load | store⟩ := pointSnapshot_data s source notTemp offset 16 a present
    · rw [load]
      have span : InRegion (s.reg source) 128 (s.reg source + wordOffset i) .double :=
        ⟨8 * i, by change 8 * i + 8 ≤ 128; omega, by change 8 * i % 8 = 0; omega, rfl⟩
      exact ⟨span.permitted_read read.aligned (caller_read_of_bytes _ _ _ read.read),
        read.ram.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩
    · rw [store, BitVec.ofNat_add, ← BitVec.add_assoc]
      have span : InRegion (s.reg 2#5 + BitVec.ofNat 64 offset) 128
          (s.reg 2#5 + BitVec.ofNat 64 offset + wordOffset i) .double :=
        ⟨8 * i, by change 8 * i + 8 ≤ 128; omega, by change 8 * i % 8 = 0; omega, rfl⟩
      exact ⟨span.permitted_write write.aligned (caller_write_of_bytes _ _ _ write.write),
        write.ram.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩
  exact segmentFromLoadedText base leading image trailing (snapshotCode source offset 16) pc even
    text.loaded extent text.ram text.exec padding packed
    (fun a mem => (permitted a mem).1) (fun a mem => (permitted a mem).2)

end Crypto.Ed25519.PublicKey.RISCV64
