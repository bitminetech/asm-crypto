import Proofs.SHA512OneShot.X86CallerCompressorSite
import Proofs.SHA512OneShot.FrameOffsets

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem callerFrameSub (stack : Val) (n : Nat) (fits : n ≤ 1032) :
    stack - BitVec.ofNat 64 n = stack - 1032#64 + BitVec.ofNat 64 (1032 - n) := by
  have total : (1032#64 : Val) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1032 - n) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  rw [total, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem callerCompressor_outside {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (present : messageBlocks m.bytes.data ≠ [])
    (p : Val) (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
    (enterFullCall (callerBlockFront s)).mem.read p = s.mem.read p := by
  rw [show (enterFullCall (callerBlockFront s)).mem = _ from (callerCompressorSite call present).memory,
    show (callerBlockFront s).mem = _ from (callerUpdateFront call).memory]
  have link : 8 ≤ (p - (s.regs.get .rsp - 336#64)).toNat := by
    rw [callerFrameSub _ 336 (by decide)]
    exact Crypto.SHA512OneShot.frameOffset _ _ 696 1032 8 (by decide) (by decide) outside
  have count : 8 ≤ (p - (s.regs.get .rsp - 264#64 + 64#64)).toNat := by
    rw [callerFrameSub _ 264 (by decide), BitVec.add_assoc,
      show BitVec.ofNat 64 (1032 - 264) + 64#64 = BitVec.ofNat 64 832 from rfl]
    exact Crypto.SHA512OneShot.frameOffset _ _ 832 1032 8 (by decide) (by decide) outside
  rw [store64_outside _ _ _ _ link, store64_outside _ _ _ _ count]
  exact callerUpdateSaved_outside call p outside

set_option maxRecDepth 8192 in
theorem callerCompressor_payload {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (present : messageBlocks m.bytes.data ≠ []) :
    Crypto.SHA512OneShot.RISCV64.MessageBytes (byteView (enterFullCall (callerBlockFront s)).mem)
      ((callMemory base s extent).payload m).base m.bytes.data := by
  intro i hi
  have loc := caller_region_contains_offset _ call.memory.payload_valid i hi
  have kept := callerCompressor_outside call present _ (call.memory.frame_outside (.inl (call.memory.payload_inside loc)))
  have ret := congrArg UInt8.ofBitVec kept
  change UInt8.ofBitVec ((enterFullCall (callerBlockFront s)).mem.read
    (((callMemory base s extent).payload m).base + BitVec.ofNat 64 i)) = _
  rw [ret]
  change UInt8.ofBitVec ((byteView s.mem).read8 (s.regs.get .rdi + BitVec.ofNat 64 m.offset + BitVec.ofNat 64 i)) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, call.input.bytes ⟨i, hi⟩]
  change m.bytes[i]! = _
  exact getElem!_pos m.bytes i hi

theorem callerCompressor_constants {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (present : messageBlocks m.bytes.data ≠ []) (i : Fin 80) :
    (enterFullCall (callerBlockFront s)).mem.readSize .q (base + 1808#64 + BitVec.ofNat 64 (8 * i.val)) =
      roundConstant i := by
  rw [← call.image.constants i, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  have within : (callMemory base s extent).image.Contains (base + 1808#64 + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 1808 = 1808#64 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.imageValid _
      (by change 1808 + (8 * i.val + j.val) < 2512; have := i.isLt; have := j.isLt; omega)
  have byte := callerCompressor_outside call present _ (call.memory.frame_outside (.inr (.inr within)))
  exact congrArg (fun b => some (none, b)) byte

end Crypto.SHA512OneShot.X86_64
