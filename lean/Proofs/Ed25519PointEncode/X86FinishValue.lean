import Proofs.Ed25519PointEncode.X86Finish

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (byteView byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.X86_64.FieldReplay (loaded)

attribute [local irreducible] encodedPointStored

set_option maxRecDepth 12000 in
theorem finishWords (s : Cpu) (access : EncodeFinishAccess s) :
    memoryWords (encodedPointStored s) (s.regs.get .rbx) = setSignBit (encodeXLimb s) (encodeYLimb s) := by
  let out := encodedPointStored s
  let dst := s.regs.get .rbx
  let result := setSignBit (encodeXLimb s) (encodeYLimb s)
  let signed := s.mem.writeSize .q (dst + 24#64) result.high
  have memory : byteView out.mem = writeWords (byteView signed) dst (copyValue s) 3 := finishMemory s access
  have words (i : Fin 3) : out.mem.readSize .q (dst + BitVec.ofNat 64 (8 * i.val)) = copyValue s i.val := by
    rw [byteView_read64, memory]
    exact writeWords_word _ _ _ 3 i.val i.isLt (by decide)
  have low : out.mem.readSize .q dst = result.low := by
    simpa [copyValue, encodeYLimb, memoryWords, result, setSignBit] using words ⟨0, by decide⟩
  have midLow : out.mem.readSize .q (dst + 8) = result.midLow := by
    change out.mem.readSize .q (dst + 8#64) = s.mem.readSize .q ((s.regs.get .rsp + 32#64) + 8#64)
    rw [BitVec.add_assoc, show 32#64 + 8#64 = 40#64 from rfl]
    exact words ⟨1, by decide⟩
  have midHigh : out.mem.readSize .q (dst + 16) = result.midHigh := by
    change out.mem.readSize .q (dst + 16#64) = s.mem.readSize .q ((s.regs.get .rsp + 32#64) + 16#64)
    rw [BitVec.add_assoc, show 32#64 + 16#64 = 48#64 from rfl]
    exact words ⟨2, by decide⟩
  have highKept : (byteView out.mem).read64 (dst + 24#64) = (byteView signed).read64 (dst + 24#64) := by
    rw [memory]
    apply read64_eq_of_cells
    intro i
    apply writeWords_outside
    have cancel : dst + 24#64 + BitVec.ofNat 64 i.val - dst = 24#64 + BitVec.ofNat 64 i.val := by
      rw [BitVec.add_assoc, BitVec.add_comm dst, BitVec.add_sub_cancel]
    rw [cancel]
    exact (by decide +kernel : ∀ i : Fin 8, 24 ≤ (24#64 + BitVec.ofNat 64 i.val).toNat) i
  have high : out.mem.readSize .q (dst + 24) = result.high := by
    change out.mem.readSize .q (dst + 24#64) = _
    rw [byteView_read64, highKept, ← byteView_read64]
    exact read64_write64 _ _ _
  change (⟨out.mem.readSize .q dst, out.mem.readSize .q (dst + 8), out.mem.readSize .q (dst + 16),
    out.mem.readSize .q (dst + 24)⟩ : Words) = result
  rw [low, midLow, midHigh, high]

structure FinishTail {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 100#64
  code : loaded encodeImage base s
  live : s.ms = none
  status : s.regs.get .rax = 0#64
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 152#64
  destination : s.regs.get .rbx = (outputRegion c.cpu).base

theorem FinishTail.memoryAccess {base : Val} {c : Invocation base} {s : Cpu}
    (tail : FinishTail c s) : EncodeFinishAccess s := by
  refine ⟨tail.live, ?_⟩
  intro i dst j
  rw [tail.stack, tail.destination]
  let p := c.cpu.regs.get .rsp - 152#64 + BitVec.ofNat 64 (32 + 8 * i.val) + BitVec.ofNat 64 j.val
  let area := slice (outputRegion c.cpu) (8 * dst.val) 8
  have span : 8 * dst.val + 8 ≤ (outputRegion c.cpu).bytes := by
    have := dst.isLt
    change 8 * dst.val + 8 ≤ 32
    omega
  have inStack : (stackRegion c.cpu).Contains p := by
    have addr : p = (stackRegion c.cpu).base + BitVec.ofNat 64 (272 + 8 * i.val + j.val) := by
      dsimp [p, stackRegion]
      rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [addr]
    exact caller_region_contains_offset _ c.stackValid _ (by
      change 272 + 8 * i.val + j.val < 392
      have := i.isLt
      have := j.isLt
      omega)
  change 8 ≤ (p - area.base).toNat
  exact caller_outside_delta _ (slice_valid c.outputFits span (by decide)) p (fun hit =>
    c.stackOutput p ⟨inStack, slice_inside c.outputFits span (by decide) p hit⟩)

theorem FinishTail.words {base : Val} {c : Invocation base} {s : Cpu} (tail : FinishTail c s) :
    memoryWords (encodedPointStored s) (outputRegion c.cpu).base =
      setSignBit (encodeXLimb s) (encodeYLimb s) := by
  rw [← tail.destination]
  exact finishWords s tail.memoryAccess

end Crypto.Ed25519.PointEncode.X86_64
