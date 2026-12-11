import Proofs.Ed25519PointEncode.X86PowerAreas

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside store64_outside)
open Crypto.Poly1305.X86_64 (entered_caller_state)
open Crypto.Keccak256 (byteLength)

theorem powerReturnWord {base : Val} (c : Invocation base) :
    (powerEntry c.cpu).mem.readSize .q ((powerEntry c.cpu).regs.get .rsp) = base + 39#64 := by
  rw [(powerDirectPath c).returnWord, powerPreparedSite c, BitVec.add_assoc]
  rfl

theorem powerReturnCanonical {base : Val} (c : Invocation base) :
    canonical ((powerEntry c.cpu).mem.readSize .q ((powerEntry c.cpu).regs.get .rsp)) = true := by
  rw [powerReturnWord c]
  have length : 39 < byteLength encodeImage := by decide +kernel
  exact (c.encodingCode.code 39 length).1

theorem powerEntryOutside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (powerEntry c.cpu).mem.read p = c.cpu.mem.read p := by
  rw [powerEntry_effect c]
  change ((powerPrepared (saved c.cpu)).mem.writeSize .q ((powerPrepared (saved c.cpu)).regs.get .rsp - 8#64)
    ((powerPrepared (saved c.cpu)).rip + 5#64)).read p = c.cpu.mem.read p
  rw [(powerArguments _ (saved_layout c).2.1).memory, powerArgumentStack c, BitVec.sub_sub]
  have strip (off count : Nat) (fits : off + count ≤ 392) (positive : 0 < count) :
      count ≤ (p - (slice (stackRegion c.cpu) off count).base).toNat := by
    have absent : ¬(slice (stackRegion c.cpu) off count).Contains p := fun inside =>
      outside (slice_inside c.stackValid fits positive p inside)
    exact caller_outside_delta _ (slice_valid c.stackValid fits positive) p absent
  have linkBase : (slice (stackRegion c.cpu) 232 8).base = c.cpu.regs.get .rsp - 160#64 := by
    rw [← powerReturnSlice c]
    exact powerEntry_sp c
  have saveBase : (slice (stackRegion c.cpu) 344 48).base = savedBase c.cpu := by
    unfold slice stackRegion savedBase
    change c.cpu.regs.get .rsp - 392#64 + 344#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  have link := strip 232 8 (by decide) (by decide)
  rw [linkBase] at link
  have slots := strip 344 48 (by decide) (by decide)
  rw [saveBase] at slots
  rw [show 152#64 + 8#64 = 160#64 by decide, store64_outside _ _ _ _ link,
    saved_effect c, (entered_caller_state c.cpu 104#64 4).2.2.2, ← frame_saved_memory .entry c.cpu]
  exact frame_saved_outside .entry c.cpu p slots

end Crypto.Ed25519.PointEncode.X86_64
