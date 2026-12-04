import Proofs.KzgFrFromDigest.X86Prepared

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (read8_of_cell address_reconstruct caller_outside_delta caller_region_contains_offset bv_add_sub_add_left)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (read64_write64 byteView_read64 byteView byteView_read)

theorem outside_offset (base p : Val) (extent off width : Nat) (fits : off + width ≤ extent)
    (away : extent ≤ (p - base).toNat) :
    width ≤ (p - (base + BitVec.ofNat 64 off)).toNat := by
  nth_rw 1 [← address_reconstruct base p]
  rw [bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have size := (p - base).isLt
  rw [Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

theorem literal_outside (m : Mem) (base p : Val) (value : Words) (outside : 32 ≤ (p - base).toNat) :
    (literalMemory m base value).read p = m.read p := by
  have away (o : Nat) (fit : o + 8 ≤ 32) := outside_offset base p 32 o 8 fit outside
  unfold literalMemory
  rw [store64_outside _ _ _ _ (away 24 (by decide)), store64_outside _ _ _ _ (away 16 (by decide)),
    store64_outside _ _ _ _ (away 8 (by decide)), store64_outside _ _ _ _ (by omega)]

private theorem word_separate (m : Mem) (base value : Val) (read write : Nat)
    (limit : max read write + 8 < 2 ^ 64) (apart : read + 8 ≤ write ∨ write + 8 ≤ read) :
    (m.writeSize .q (base + BitVec.ofNat 64 write) value).readSize .q (base + BitVec.ofNat 64 read) =
    m.readSize .q (base + BitVec.ofNat 64 read) := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  apply store64_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : read + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : write < 2 ^ 64)]
  omega

theorem literal_words (m : Mem) (p : Val) (value : Words) :
    readLimbs (literalMemory m p value) p = value := by
  simp only [readLimbs, literalMemory, ← byteView_read64]
  have read_low (mem : Mem) (v : Val) (off : Nat) (sep : 8 ≤ off) (limit : off + 8 < 2^64) :
      (mem.writeSize .q (p + BitVec.ofNat 64 off) v).readSize .q p = mem.readSize .q p := by
    simpa only [BitVec.add_zero] using word_separate mem p v 0 off (by omega) (.inl sep)
  rw [read_low _ _ 24 (by decide) (by decide), read_low _ _ 16 (by decide) (by decide),
    read_low _ _ 8 (by decide) (by decide), read64_write64,
    word_separate _ p _ 8 24 (by decide) (.inl (by decide)),
    word_separate _ p _ 8 16 (by decide) (.inl (by decide)), read64_write64,
    word_separate _ p _ 16 24 (by decide) (.inl (by decide)), read64_write64, read64_write64]

theorem literal_relative (s : Cpu) : locals s = nestedEntry s + 8#64 := by
  rw [locals, nestedEntry]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem CallReady.multiply_literal {base : Val} {s : Cpu} (r : CallReady base s) :
    readLimbs (called s).mem ((called s).regs.get .rsi) = digestWords (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (s.regs.get .rsi) := by
  rw [r.memory, r.left]
  have word (off : Nat) (fits : off + 16 < 2 ^ 64) :
      ((literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s) (digestWords (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (s.regs.get .rsi))).writeSize .q
        (nestedEntry s) (continueAt base)).readSize .q (locals s + BitVec.ofNat 64 off) =
      (literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s) (digestWords (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (s.regs.get .rsi))).readSize .q
        (locals s + BitVec.ofNat 64 off) := by
    have pos : locals s + BitVec.ofNat 64 off = nestedEntry s + BitVec.ofNat 64 (8 + off) := by
      rw [literal_relative s, BitVec.ofNat_add, BitVec.add_assoc]
    rw [pos]
    simpa only [BitVec.add_zero] using word_separate
      (literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s) (digestWords (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (s.regs.get .rsi)))
      (nestedEntry s) (continueAt base) (8 + off) 0 (by omega) (.inr (by omega))
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  refine Eq.trans ?_ (literal_words (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s) _)
  simp only [readLimbs, ← byteView_read64]
  rw [low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]


theorem CallReady.return_word {base : Val} {s : Cpu} (r : CallReady base s) :
    (called s).mem.readSize .q ((called s).regs.get .rsp) = continueAt base := by
  rw [r.memory, r.stack, read64_write64]

attribute [local irreducible] called entered literalMemory

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem CallReady.outside {base : Val} {s : Cpu} (r : CallReady base s) (p : Val)
    (away : 96 ≤ (p - nestedEntry s).toNat) : (called s).mem.read p = s.mem.read p := by
  have saved : Crypto.HMACSHA256.X86_64.savedBase s = nestedEntry s + 48#64 := by
    simp only [Crypto.HMACSHA256.X86_64.savedBase, nestedEntry, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have avoidLiteral : 32 ≤ (p - locals s).toNat := by
    rw [literal_relative]
    exact outside_offset _ _ 96 8 32 (by decide) away
  have avoidSaved : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := by
    rw [saved]
    exact outside_offset _ _ 96 48 48 (by decide) away
  have callBytes : 8 ≤ (p - nestedEntry s).toNat := by omega
  calc
    (called s).mem.read p = ((literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s) (digestWords (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (s.regs.get .rsi))).writeSize
      .q (nestedEntry s) (continueAt base)).read p := congrArg (fun m : Mem => m.read p) r.memory
    _ = (literalMemory (Crypto.HMACSHA256.X86_64.pushedMemory s 6) (locals s) (digestWords (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s 6)) (s.regs.get .rsi))).read p :=
      store64_outside _ _ _ _ callBytes
    _ = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p := literal_outside _ _ _ _ avoidLiteral
    _ = (Crypto.HMACSHA256.X86_64.enteredFrame .key s).mem.read p :=
      congrArg (fun m : Mem => m.read p) (Crypto.HMACSHA256.X86_64.frame_saved_memory .key s).symm
    _ = s.mem.read p := Crypto.HMACSHA256.X86_64.frame_saved_outside .key s p avoidSaved

def wideStack (s : Cpu) : Region := ⟨stack s - 136#64, 144⟩

def nestedScratch (s : Cpu) : Region := ⟨(wideStack s).base, 40⟩
def wrapperWrites (s : Cpu) : Region := ⟨nestedEntry s, 96⟩

theorem CallReady.saved_base {base : Val} {s : Cpu} (r : CallReady base s) :
    Crypto.Kzg.FrMul.X86_64.savedBase (called s) = (wideStack s).base := by
  rw [Crypto.Kzg.FrMul.X86_64.savedBase, r.stack, nestedEntry, wideStack, BitVec.sub_sub]
  rfl

theorem CallReady.full_preserves {base : Val} {s : Cpu} (r : CallReady base s) (p : Val)
    (avoidsInner : 40 ≤ (p - (nestedScratch s).base).toNat) (avoidsOuter : 96 ≤ (p - (wrapperWrites s).base).toNat) :
    (Crypto.Kzg.FrMul.X86_64.pushed (called s)).mem.read p = s.mem.read p := by
  have cells := Crypto.Kzg.FrMul.X86_64.pushed_byte (called s) p
    (by simpa only [r.saved_base, nestedScratch] using avoidsInner)
  have read := read8_of_cell p cells
  rw [byteView_read, byteView_read] at read
  exact read.trans (r.outside p avoidsOuter)

theorem CallReady.full_word {base : Val} {s : Cpu} (r : CallReady base s)
    (inner : (nestedScratch s).Valid) (outer : (wrapperWrites s).Valid)
    (region : Region) (valid : region.Valid) (awayInner : (nestedScratch s).Disjoint region)
    (awayOuter : (wrapperWrites s).Disjoint region) (off : Nat) (fits : off + 8 ≤ region.bytes) :
    (Crypto.Kzg.FrMul.X86_64.pushed (called s)).mem.readSize .q (region.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (region.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  have here : region.Contains (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset region valid _ (by omega)
  exact r.full_preserves _
    (caller_outside_delta _ inner _ (fun there => awayInner _ ⟨there, here⟩))
    (caller_outside_delta _ outer _ (fun there => awayOuter _ ⟨there, here⟩))

end Crypto.Kzg.FrFromDigest.X86_64
