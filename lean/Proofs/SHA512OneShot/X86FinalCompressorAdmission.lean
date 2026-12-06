import Proofs.SHA512OneShot.X86OneBlockAdmission
import Proofs.SHA512OneShot.X86CallerBlockOperand
import Proofs.SHA512OneShot.X86CallerFinalData

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.X86_64 (hashAddress)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)

structure FinalCompressionSite (base : Val) (caller entry : Cpu) (block : Block) : Prop where
  pc : entry.rip = base + 672#64
  stack : entry.regs.get .rsp = caller.regs.get .rsp - 336#64
  hash : hashAddress entry = caller.regs.get .rsp - 264#64
  bytes : entry.regs.get .rsi = caller.regs.get .rsp - 264#64 + 72#64
  count : entry.regs.get .rdx = 1#64
  live : entry.ms = none
  returnCanonical : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true
  outside : ∀ p, 1032 ≤ (p - (caller.regs.get .rsp - 1032#64)).toNat → entry.mem.read p = caller.mem.read p
  read : blockFromBytes (byteView entry.mem) (entry.regs.get .rsi) = block

theorem moveBase (p a b c : Val) : p - a + b - (p - c) = c - a + b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  calc
    p + -a + b + (-p + c) = (p + -p) + (c + -a + b) := by ac_rfl
    _ = c + -a + b := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

theorem blockFromBytes_cells (left right : Mem) (p : Val)
    (same : ∀ j < 128, left.read (p + BitVec.ofNat 64 j) = right.read (p + BitVec.ofNat 64 j)) :
    blockFromBytes (byteView left) p = blockFromBytes (byteView right) p := by
  apply Vector.ext
  intro i h
  rw [blockFromBytes, blockFromBytes, Vector.getElem_ofFn, Vector.getElem_ofFn]
  congr 2
  unfold Crypto.SHA512Block.wellOrderedBytes
  apply List.map_congr_left
  intro j seen
  simp only [List.mem_range] at seen
  rw [byteView_read, byteView_read, BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
  exact congrArg UInt8.ofBitVec (same (8 * i + j) (by omega))

set_option maxRecDepth 8192 in
theorem finalCompressor_admission {base : Val} {s t : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (block : Block) (site : FinalCompressionSite base s t block) :
    CompressorInput t [block] := by
  let opened := blockStart 1 t
  have started := oneBlockStart t site.live site.count
  have stack : callerStack t 648#64 = s.regs.get .rsp - 1032#64 := by
    rw [callerStack, site.stack, BitVec.sub_sub, BitVec.sub_sub]; rfl
  have sp : opened.regs.get .rsp = s.regs.get .rsp - 1032#64 := started.stack.trans stack
  have pc : opened.rip = base + 706#64 := by
    rw [show opened.rip = _ from started.pc, site.pc, BitVec.add_assoc]; rfl
  have outside (p : Val) (beyond : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat) :
      opened.mem.read p = s.mem.read p :=
    (started.outside p (by rw [stack]; exact (by decide : 696 ≤ 1032).trans beyond)).trans (site.outside p beyond)
  have source : opened.regs.get .rsi = s.regs.get .rsp - 264#64 + 72#64 := started.source.trans site.bytes
  have apart (j : Nat) (fits : j < 128) :
      696 ≤ (opened.regs.get .rsi + BitVec.ofNat 64 j - (s.regs.get .rsp - 1032#64)).toNat := by
    rw [source, BitVec.add_assoc, moveBase]
    change 696 ≤ (768#64 + (72#64 + BitVec.ofNat 64 j)).toNat
    rw [← BitVec.add_assoc]
    change 696 ≤ (840#64 + BitVec.ofNat 64 j).toNat
    rw [BitVec.toNat_add, show (840#64).toNat = 840 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : 840 + j < 2^64)]
    omega
  have words : blockFromBytes (byteView opened.mem) (opened.regs.get .rsi) = block := by
    refine Eq.trans (blockFromBytes_cells opened.mem t.mem _ (fun j h => ?_)) ?_
    · exact started.outside _ (by rw [stack]; exact apart j h)
    · rw [started.source]; exact site.read
  have separated (j : Fin 16) (k : Fin 8) :
      128 ≤ (opened.regs.get .rsi + wordOffset j.val + BitVec.ofNat 64 k.val - opened.regs.get .rsp).toNat := by
    rw [sp, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (by decide : 128 ≤ 696).trans (apart _ (by have := j.isLt; have := k.isLt; omega))
  have first := blockOperandFromMemory call block pc sp (started.context.trans site.hash) started.live outside separated words
  have save : savedBase t = s.regs.get .rsp - 384#64 := by rw [savedBase, site.stack, BitVec.sub_sub]; rfl
  refine ⟨site.live, site.count, by change 1 < 2^64; decide, ?_, ⟨first, True.intro⟩, site.returnCanonical, ?_, ?_, ?_⟩
  · intro _
    rw [site.pc, BitVec.add_assoc]
    exact call.canonical _ (.inl (.inl (.inr (caller_region_contains_offset _ call.memory.imageValid 1784
      (by change 1784 < 2512; decide)))))
  · intro j fits
    rw [site.hash, stack, moveBase]
    change 696 ≤ (768#64 + BitVec.ofNat 64 j).toNat
    rw [BitVec.toNat_add, show (768#64).toNat = 768 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : 768 + j < 2^64)]
    omega
  · intro j k
    rw [site.hash, save, BitVec.add_assoc, moveBase]
    exact (show ∀ j : Fin 6, ∀ k : Fin 8, 64 ≤ (264#64 - 384#64 +
      (BitVec.ofNat 64 (savedOffset j) + BitVec.ofNat 64 k.val)).toNat by decide +kernel) j k
  · intro j
    rw [site.hash, site.stack, moveBase]
    exact (show ∀ j : Fin 8, 64 ≤ (264#64 - 336#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j

end Crypto.SHA512OneShot.X86_64
