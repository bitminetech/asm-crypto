import Proofs.KzgFrCanonical.X86Memory
import Proofs.BlsFpMul.X86StandardCall
import Proofs.BlsFpCanonical.X86StandardPrepared

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (read8_of_cell address_reconstruct caller_outside_delta caller_region_contains_offset bv_add_sub_add_left)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open Crypto.X86_64 (read64_write64 byteView_read64 byteView byteView_read)

open Crypto.Kzg.FrCanonical.X86_64 (outside_offset word_separate)

theorem literal_outside (m : Mem) (base p : Val) (outside : 48 ≤ (p - base).toNat) :
    (literalMemory m base).read p = m.read p := by
  have away (o : Nat) (fit : o + 8 ≤ 48) := outside_offset base p 48 o 8 fit outside
  unfold literalMemory
  rw [store64_outside _ _ _ _ (away 40 (by decide)), store64_outside _ _ _ _ (away 32 (by decide)),
    store64_outside _ _ _ _ (away 24 (by decide)), store64_outside _ _ _ _ (away 16 (by decide)),
    store64_outside _ _ _ _ (away 8 (by decide)), store64_outside _ _ _ _ (by omega)]

theorem literal_words (m : Mem) (p : Val) :
    readLimbs (literalMemory m p) p = (⟨1, 0, 0, 0, 0, 0⟩ : Words) := by
  simp only [readLimbs, literalMemory]
  have zero (memory : Mem) (off : Nat) (apart : 8 ≤ off) (bounds : off + 8 < 2 ^ 64) :
      (memory.writeSize .q (p + BitVec.ofNat 64 off) 0).readSize .q p = memory.readSize .q p := by
    simpa only [BitVec.add_zero] using word_separate memory p 0 0 off (by omega) (.inl apart)
  rw [zero _ 40 (by decide) (by decide), zero _ 32 (by decide) (by decide),
    zero _ 24 (by decide) (by decide), zero _ 16 (by decide) (by decide),
    zero _ 8 (by decide) (by decide), read64_write64]
  rw [word_separate _ p 0 8 40 (by decide) (.inl (by decide)),
    word_separate _ p 0 8 32 (by decide) (.inl (by decide)),
    word_separate _ p 0 8 24 (by decide) (.inl (by decide)),
    word_separate _ p 0 8 16 (by decide) (.inl (by decide)), read64_write64]
  rw [word_separate _ p 0 16 40 (by decide) (.inl (by decide)),
    word_separate _ p 0 16 32 (by decide) (.inl (by decide)),
    word_separate _ p 0 16 24 (by decide) (.inl (by decide)), read64_write64]
  rw [word_separate _ p 0 24 40 (by decide) (.inl (by decide)),
    word_separate _ p 0 24 32 (by decide) (.inl (by decide)), read64_write64]
  rw [word_separate _ p 0 32 40 (by decide) (.inl (by decide)), read64_write64, read64_write64]

theorem literal_relative (s : Cpu) : locals s = nestedEntry s + 8#64 := by
  rw [locals, nestedEntry]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem CallReady.multiply_literal {base : Val} {s : Cpu} (r : CallReady base s) :
    readLimbs (called s).mem ((called s).regs.get .rsi) = (⟨1, 0, 0, 0, 0, 0⟩ : Words) := by
  rw [r.memory, r.right]
  have word (off : Nat) (fits : off + 16 < 2 ^ 64) :
      ((literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s)).writeSize .q
        (nestedEntry s) (continueAt base)).readSize .q (locals s + BitVec.ofNat 64 off) =
      (literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s)).readSize .q
        (locals s + BitVec.ofNat 64 off) := by
    have pos : locals s + BitVec.ofNat 64 off = nestedEntry s + BitVec.ofNat 64 (8 + off) := by
      rw [literal_relative s, BitVec.ofNat_add, BitVec.add_assoc]
    rw [pos]
    simpa only [BitVec.add_zero] using word_separate
      (literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s))
      (nestedEntry s) (continueAt base) (8 + off) 0 (by omega) (.inr (by omega))
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  rw [← literal_words (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s)]
  simp only [readLimbs]
  rw [low, word 8 (by decide), word 16 (by decide), word 24 (by decide), word 32 (by decide), word 40 (by decide)]

theorem CallReady.return_word {base : Val} {s : Cpu} (r : CallReady base s) :
    (called s).mem.readSize .q ((called s).regs.get .rsp) = continueAt base := by
  rw [r.memory, r.stack, read64_write64]

attribute [local irreducible] called entered literalMemory

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem CallReady.outside {base : Val} {s : Cpu} (r : CallReady base s) (p : Val)
    (away : 112 ≤ (p - nestedEntry s).toNat) : (called s).mem.read p = s.mem.read p := by
  have saved : Crypto.HMACSHA256.X86_64.savedBase s = nestedEntry s + 64#64 := by
    simp only [Crypto.HMACSHA256.X86_64.savedBase, nestedEntry, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have avoidLiteral : 48 ≤ (p - locals s).toNat := by
    rw [literal_relative]
    exact outside_offset _ _ 112 8 48 (by decide) away
  have avoidSaved : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := by
    rw [saved]
    exact outside_offset _ _ 112 64 48 (by decide) away
  have callBytes : 8 ≤ (p - nestedEntry s).toNat := by omega
  calc
    (called s).mem.read p = ((literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s)).writeSize
      .q (nestedEntry s) (continueAt base)).read p := congrArg (fun m : Mem => m.read p) r.memory
    _ = (literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s)).read p :=
      store64_outside _ _ _ _ callBytes
    _ = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p := literal_outside _ _ _ avoidLiteral
    _ = (Crypto.HMACSHA256.X86_64.enteredFrame .key s).mem.read p :=
      congrArg (fun m : Mem => m.read p) (Crypto.HMACSHA256.X86_64.frame_saved_memory .key s).symm
    _ = s.mem.read p := Crypto.HMACSHA256.X86_64.frame_saved_outside .key s p avoidSaved

def wideStack (s : Cpu) : Region := ⟨stack s - 168#64, 176⟩

def nestedScratch (s : Cpu) : Region := ⟨(wideStack s).base, 56⟩
def wrapperWrites (s : Cpu) : Region := ⟨nestedEntry s, 112⟩

theorem CallReady.saved_base {base : Val} {s : Cpu} (r : CallReady base s) :
    Crypto.BlsFpMul.X86_64.StandardCall.savedBase (called s) = (wideStack s).base := by
  rw [Crypto.BlsFpMul.X86_64.StandardCall.savedBase, r.stack, nestedEntry, wideStack, BitVec.sub_sub]
  rfl

theorem CallReady.full_preserves {base : Val} {s : Cpu} (r : CallReady base s) (p : Val)
    (avoidsInner : 56 ≤ (p - (nestedScratch s).base).toNat) (avoidsOuter : 112 ≤ (p - (wrapperWrites s).base).toNat) :
    (Crypto.BlsFpMul.X86_64.StandardCall.afterSave (called s)).mem.read p = s.mem.read p := by
  have cells := Crypto.BlsFpMul.X86_64.StandardCall.pushed_byte (called s) p
    (by simpa only [r.saved_base, nestedScratch] using avoidsInner)
  have read := read8_of_cell p cells
  rw [byteView_read, byteView_read] at read
  exact read.trans (r.outside p avoidsOuter)

theorem CallReady.full_word {base : Val} {s : Cpu} (r : CallReady base s)
    (inner : (nestedScratch s).Valid) (outer : (wrapperWrites s).Valid)
    (region : Region) (valid : region.Valid) (awayInner : (nestedScratch s).Disjoint region)
    (awayOuter : (wrapperWrites s).Disjoint region) (off : Nat) (fits : off + 8 ≤ region.bytes) :
    (Crypto.BlsFpMul.X86_64.StandardCall.afterSave (called s)).mem.readSize .q (region.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (region.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have here : region.Contains (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset region valid _ (by omega)
  exact r.full_preserves _
    (caller_outside_delta _ inner _ (fun there => awayInner _ ⟨there, here⟩))
    (caller_outside_delta _ outer _ (fun there => awayOuter _ ⟨there, here⟩))

end Crypto.BlsFpCanonical.X86_64.StandardCall
