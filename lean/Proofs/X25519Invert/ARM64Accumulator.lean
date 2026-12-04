import Proofs.X25519Invert.ARM64RoundResources

namespace Crypto.X25519.Invert.ARM64

open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul.ARM64 (SerialResult inputLeft inputRight nthWord resultWords stackImage scratch)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def accumulator (s : Arm64.State) : Words := readWords s.mem (s.sp + 32#64)

def savedInput (s : Arm64.State) : Words := readWords s.mem s.sp

def CallSite.rhs : CallSite → Arm64.State → Words
  | .square => accumulator
  | .multiply => savedInput

theorem read_store (m : Arm64.Memory) (p : BitVec 64) (w : Words) :
    readWords (storeWords m p w) p = w := by
  have stores : storeWords m p w = writeWords m p (nthWord w) 4 := by
    simp [storeWords, writeWords, nthWord]
  rw [stores]
  have w0 := writeWords_word m p (nthWord w) 4 0 (by decide) (by decide)
  have w1 := writeWords_word m p (nthWord w) 4 1 (by decide) (by decide)
  have w2 := writeWords_word m p (nthWord w) 4 2 (by decide) (by decide)
  have w3 := writeWords_word m p (nthWord w) 4 3 (by decide) (by decide)
  change (writeWords m p (nthWord w) 4).read64 (p + 0#64) = w.low at w0
  change (writeWords m p (nthWord w) 4).read64 (p + 8) = w.midLow at w1
  change (writeWords m p (nthWord w) 4).read64 (p + 16) = w.midHigh at w2
  change (writeWords m p (nthWord w) 4).read64 (p + 24) = w.high at w3
  have zero : p + 0#64 = p := BitVec.add_zero _
  rw [zero] at w0
  cases w
  simp only [readWords, w0, w1, w2, w3]

theorem CallSite.accumulator_product (site : CallSite) (s out : Arm64.State)
    (effect : SerialResult (site.callee s) out)
    (product : RepresentsProduct (inputLeft (site.callee s)).bytes (inputRight (site.callee s)).bytes
      (resultWords (site.callee s)).bytes) :
    RepresentsProduct (accumulator s).bytes ((site.rhs s).bytes) (accumulator out).bytes := by
  obtain ⟨outPtr, leftPtr, rightPtr, _, prepareSP, prepareMem, _⟩ := site.prepare_effect s
  have mem : (site.callee s).mem = s.mem := (site.memory _).trans prepareMem
  have sp : out.sp = s.sp := effect.stack.trans ((site.enter_stack _).trans prepareSP)
  have outAddr : (site.callee s).readReg64 .x0 = s.sp + 32#64 :=
    (site.enter_keeps _ (by decide : (0#5 : BitVec 5) ≠ 30#5)).trans outPtr
  have leftAddr : (site.callee s).readReg64 .x1 = s.sp + 32#64 :=
    (site.enter_keeps _ (by decide : (1#5 : BitVec 5) ≠ 30#5)).trans leftPtr
  have rightAddr : (site.callee s).readReg64 .x2 = s.sp + site.rightOffset.zeroExtend 64 :=
    (site.enter_keeps _ (by decide : (2#5 : BitVec 5) ≠ 30#5)).trans rightPtr
  have result : accumulator out = resultWords (site.callee s) := by
    unfold accumulator
    rw [sp, effect.memory, outAddr]
    exact read_store _ _ _
  rw [result]
  unfold inputLeft inputRight at product
  rw [mem, leftAddr, rightAddr] at product
  cases site
  · exact product
  · change RepresentsProduct (accumulator s).bytes (readWords s.mem (s.sp + 0#64)).bytes _ at product
    simpa only [BitVec.add_zero] using product

theorem translated_difference (base x y : BitVec 64) :
    (base + x) - (base + y) = x - y := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    _ = (base + -base) + (x + -y) := by ac_rfl
    _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]

theorem CallSite.keeps_input (site : CallSite) (s out : Arm64.State)
    (effect : SerialResult (site.callee s) out) : savedInput out = savedInput s := by
  obtain ⟨outPtr, _, _, _, prepSP, prepMem, _⟩ := site.prepare_effect s
  have mem : (site.callee s).mem = s.mem := (site.memory _).trans prepMem
  have sp : (site.callee s).sp = s.sp := (site.enter_stack _).trans prepSP
  have outAddr : (site.callee s).readReg64 .x0 = s.sp + 32#64 :=
    (site.enter_keeps _ (by decide : (0#5 : BitVec 5) ≠ 30#5)).trans outPtr
  have layout : out.mem = writeWords (stackImage (site.callee s)) (s.sp + 32#64)
      (nthWord (resultWords (site.callee s))) 4 := by
    rw [effect.memory, outAddr]
    simp [storeWords, writeWords, nthWord]
  have same (k : Nat) (hk : k < 32) :
      out.mem.cells (s.sp + BitVec.ofNat 64 k) = s.mem.cells (s.sp + BitVec.ofNat 64 k) := by
    have first : 8 * 4 ≤ ((s.sp + BitVec.ofNat 64 k) - (s.sp + 32#64)).toNat := by
      rw [translated_difference, BitVec.toNat_sub, BitVec.toNat_ofNat k 64]
      have bounded : k < 2^64 := by omega
      rw [Nat.mod_eq_of_lt bounded]
      change 32 ≤ (2^64 - 32 + k) % 2^64
      rw [Nat.mod_eq_of_lt (by omega : 2^64 - 32 + k < 2^64)]
      omega
    have second : 8 * 8 ≤ ((s.sp + BitVec.ofNat 64 k) - scratch (site.callee s)).toNat := by
      rw [scratch, sp, BitVec.sub_eq_add_neg s.sp, translated_difference]
      change 64 ≤ (BitVec.ofNat 64 k - (-64#64)).toNat
      rw [BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.toNat_add, BitVec.toNat_ofNat k 64]
      have bounded : k < 2^64 := by omega
      rw [Nat.mod_eq_of_lt bounded]
      change 64 ≤ (k + 64) % 2^64
      rw [Nat.mod_eq_of_lt (by omega : k + 64 < 2^64)]
      omega
    rw [layout, writeWords_outside _ _ _ _ _ first, stackImage,
      writeWords_outside _ _ _ _ _ second, mem]
  have each (i : Fin 4) :
      out.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply same
    have := i.isLt
    have := j.isLt
    omega
  have w0 := each 0
  have w1 := each 1
  have w2 := each 2
  have w3 := each 3
  change out.mem.read64 (s.sp + 0) = s.mem.read64 (s.sp + 0) at w0
  change out.mem.read64 (s.sp + 8) = s.mem.read64 (s.sp + 8) at w1
  change out.mem.read64 (s.sp + 16) = s.mem.read64 (s.sp + 16) at w2
  change out.mem.read64 (s.sp + 24) = s.mem.read64 (s.sp + 24) at w3
  have zero : s.sp + (0 : BitVec 64) = s.sp := BitVec.add_zero _
  rw [zero] at w0
  simp only [savedInput, effect.stack.trans sp, readWords, w0, w1, w2, w3]

end Crypto.X25519.Invert.ARM64
