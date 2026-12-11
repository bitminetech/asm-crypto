import Proofs.Ed25519FePow.RISCV64FreshFragments
import Proofs.RISCV64.SailBorrowPlacement

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op Replay CodeGrants execute decodeChunk loaded dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode observedPolyReplay
  borrowedSegment_observed forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private theorem regionByte {r : Region} (window : RAMWindow r.base r.bytes) (p : Addr)
    (inside : r.Contains p) : RAMWindow p 1 := by
  have addr := address_reconstruct r.base p
  have delta : (p - r.base).toNat < r.bytes := by
    obtain ⟨lo, hi⟩ := inside
    rw [BitVec.toNat_sub_of_le (show r.base ≤ p from lo)]
    omega
  rw [← addr]
  exact window.offset (by omega) (by decide)

theorem Invocation.ram {base : Addr} (c : Invocation base) (p : Addr)
    (held : (scope base c.cpu).protected p) : RAMWindow p 1 := by
  rcases held with (a | b | d | e) | (s | o)
  · exact regionByte c.text.ram p a
  · exact regionByte c.multiplier.ram p b
  · exact regionByte c.inputRAM p d
  · exact regionByte c.exponentRAM p e
  · exact regionByte c.stack.ram p s
  · exact regionByte c.outputRAM p o

def childEvents (square : Bool) (s : CPU) : List (List Access) :=
  observePolyCode (mulArgs square) s ++ observePolyCode Crypto.Ed25519.FeMul.RISCV64.program (mulEntry square s)

theorem ChildSite.trace {base : Addr} {c : Invocation base} {square : Bool} {s : CPU}
    (site : ChildSite c square s) (rights : ScopedPermissions (scope base c.cpu) s.mem) :
    BorrowedSailTrace (scope base c.cpu).protected s (childEvents square s) (mulOutput square s) := by
  have call := mulEntry_segment square base s site.wrapper site.pc c.even
  have checked : Crypto.Poly1305.RISCV64.checkFragment (mulChunks square) 0 (mulArgs square) = true := by
    cases square <;> decide +kernel
  have valid : ((mulChunks square).all fun chunk => (decodeChunk chunk).any validPoly) = true := by
    cases square <;> decide +kernel
  have certificate (m : Machine) (j : Nat) (profile : DecodeProfile m) (within : j < (mulChunks square).length) :
      ChunkImageDecodeAt polyInstruction decodeChunk (mulChunks square) m j := by
    cases square
    · apply ed25519fepowproductcallDecodeAtStarts m profile j
      rw [← Option.some.inj ed25519fepowproductcallDecodeStartsComplete]
      exact List.mem_range.mpr within
    · apply ed25519fepowsquarecallDecodeAtStarts m profile j
      rw [← Option.some.inj ed25519fepowsquarecallDecodeStartsComplete]
      exact List.mem_range.mpr within
  have head :=  borrowedSegment_observed call checked valid certificate rights
  have inner := rights.preserved head.permissions
  obtain ⟨events, actual⟩ := site.native
  have code := site.childReady
  have held (j : Nat) (inImage : j < byteLength Crypto.Ed25519.FeMul.RISCV64.instructions + 2) :
      (scope base c.cpu).protected ((base + 400#64) + BitVec.ofNat 64 j) := by
    apply Or.inl
    apply Or.inr
    apply Or.inl
    apply caller_region_contains_offset (multiplierRegion base) c.multiplier.ram.noWrap
    simpa only [show byteLength Crypto.Ed25519.FeMul.RISCV64.instructions + 2 = 670 by decide +kernel] using inImage
  have fetch : CodeGrants Crypto.Ed25519.FeMul.RISCV64.instructions (base + 400#64) (mulEntry square s) := by
    refine ⟨forwardEven base 400 c.even (by decide), ?_⟩
    exact (allPerm_true_iff _ _ _ _).mpr
      (fun j valid => (allPerm_true_iff _ _ _ _).mp code.exec j (Nat.lt_of_lt_of_le valid code.length))
  have ram (observed : List Access) (inTrace : observed ∈ events) (a : Access) (present : a ∈ observed)
      (data : a.isData = true) : RAMWindow a.span.1 a.span.2 :=
    data_window_of_scope (actual.borrowed_accesses inner observed inTrace a present) c.ram data
  have leaf := BorrowedSailTrace.fromPolyReplay actual code.loaded fetch site.placement held inner ram
    Crypto.Ed25519.FeMul.RISCV64.sail_valid Crypto.Ed25519.FeMul.RISCV64.sail_decode
  have joined := head.append leaf
  rw [observedPolyReplay actual] at joined
  exact joined

end Crypto.Ed25519.FePow.RISCV64
