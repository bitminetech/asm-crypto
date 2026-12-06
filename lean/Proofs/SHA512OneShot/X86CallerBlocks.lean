import Proofs.SHA512OneShot.X86CallerBlockLoop

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.X86_64 (hashAddress)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.X86_64 (read64_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)

private theorem canonicalImage {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (offset : Nat) (fits : offset < 2512) :
    canonical (base + BitVec.ofNat 64 offset) = true :=
  call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid _ fits))))

private theorem blocksFit {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) : (messageBlocks m.bytes.data).length < 2^64 := by
  rw [messageBlocks_length]
  have := call.memory.countFits
  change m.bytes.size / 128 < 2^64
  omega

private theorem cancelStack (p a b c : Val) : p - a + b - (p - c) = c - a + b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    p + -a + b + (-p + c) = (p + -p) + (c + -a + b) := by ac_rfl
    _ = c + -a + b := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

set_option maxRecDepth 8192 in
theorem callerCompressorInput {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (positive : messageBlocks m.bytes.data ≠ []) :
    CompressorInput (enterFullCall (callerBlockFront s)) (messageBlocks m.bytes.data) := by
  let t := enterFullCall (callerBlockFront s)
  have ready := callerCompressorSite call positive
  have sp : callerStack t 648#64 = s.regs.get .rsp - 1032#64 := by
    rw [callerStack, show t.regs.get .rsp = _ from ready.stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have h : hashAddress t = s.regs.get .rsp - 264#64 := ready.hash
  have save : savedBase t = s.regs.get .rsp - 384#64 := by
    rw [savedBase, show t.regs.get .rsp = _ from ready.stack, BitVec.sub_sub]
    rfl
  refine ⟨ready.live, ready.count, blocksFit call, ?_, callerBlockLoop call positive, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [show t.rip = _ from ready.pc, BitVec.add_assoc]
    exact canonicalImage call 1784 (by decide)
  · rw [show t.mem = _ from ready.memory, show t.regs.get .rsp = _ from ready.stack, read64_write64]
    exact canonicalImage call 332 (by decide)
  · intro i range
    rw [h, sp, cancelStack]
    change 696 ≤ (768#64 + BitVec.ofNat 64 i).toNat
    rw [BitVec.toNat_add, show (768#64).toNat = 768 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : 768 + i < 2^64)]
    omega
  · intro i j
    rw [h, save]
    rw [BitVec.add_assoc, cancelStack]
    exact (show ∀ i : Fin 6, ∀ j : Fin 8, 64 ≤ (264#64 - 384#64 +
      (BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val)).toNat by decide +kernel) i j
  · intro j
    rw [h, show t.regs.get .rsp = _ from ready.stack]
    rw [cancelStack]
    exact (show ∀ j : Fin 8, 64 ≤ (264#64 - 336#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j

set_option maxRecDepth 8192 in
theorem callerUpdateBlocks {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    UpdateBlocksInput (callerBlockFront s) (messageBlocks m.bytes.data) := by
  let t := callerBlockFront s
  have ready := callerUpdateFront call
  refine ⟨ready.live, ?_, blocksFit call, ?_, ?_, callerCompressorInput call, ?_⟩
  · rw [show t.regs.get .r12 = _ from ready.length]
    exact Crypto.SHA512OneShot.RISCV64.fullBlocks m call.memory.countFits
  · intro _
    rw [show t.rip = _ from ready.pc, BitVec.add_assoc]
    exact canonicalImage call 332 (by decide)
  · intro _
    rw [show t.rip = _ from ready.pc, BitVec.add_assoc]
    exact canonicalImage call 672 (by decide)
  · intro i hi
    rw [show t.regs.get .rbx = _ from ready.context, show t.regs.get .rsp = _ from ready.stack, BitVec.sub_sub]
    rw [cancelStack]
    change 8 ≤ (72#64 + BitVec.ofNat 64 i).toNat
    rw [BitVec.toNat_add, show (72#64).toNat = 72 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : 72 + i < 2^64)]
    omega

end Crypto.SHA512OneShot.X86_64
