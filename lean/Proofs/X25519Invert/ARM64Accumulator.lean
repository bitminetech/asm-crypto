import Proofs.X25519Invert.ARM64RoundResources

namespace Crypto.X25519.Invert.ARM64

open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul.Standard.ARM64 (SerialResult inputLeft inputRight resultWords stackImage scratch)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Mul (reduceProduct)

def nthWord (w : Words) : Nat → BitVec 64
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def accumulator (s : Arm64.State) : Words := readWords s.mem (s.sp + 32#64)

def savedInput (s : Arm64.State) : Words := readWords s.mem (s.readReg64 .x21)

def squareWords (s : Arm64.State) : Words := readWords s.mem s.sp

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

theorem CallSite.output_value (site : CallSite) (s out : Arm64.State)
    (effect : SerialResult (site.callee s) out) :
    ofLE (readWords out.mem (site.output s)).bytes = reduceProduct
      (ofLE (readWords s.mem (site.left s)).bytes * ofLE (readWords s.mem (site.right s)).bytes) := by
  obtain ⟨left, right, output, _, _, prepareMem, _⟩ := site.prepare_effect s
  have mem : (site.callee s).mem = s.mem := (site.memory _).trans prepareMem
  have x0 : (site.callee s).readReg64 .x0 = site.left s :=
    (site.enter_keeps _ (by decide : (0#5 : BitVec 5) ≠ 30#5)).trans left
  have x1 : (site.callee s).readReg64 .x1 = site.right s :=
    (site.enter_keeps _ (by decide : (1#5 : BitVec 5) ≠ 30#5)).trans right
  have x2 : (site.callee s).readReg64 .x2 = site.output s :=
    (site.enter_keeps _ (by decide : (2#5 : BitVec 5) ≠ 30#5)).trans output
  rw [effect.memory, x2, read_store]
  simpa only [inputLeft, inputRight, mem, x0, x1] using product_exact (site.callee s)

theorem translated_difference (base x y : BitVec 64) :
    (base + x) - (base + y) = x - y := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    _ = (base + -base) + (x + -y) := by ac_rfl
    _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]

theorem storeWords_eq (m : Arm64.Memory) (p : BitVec 64) (w : Words) :
    storeWords m p w = writeWords m p (nthWord w) 4 := by simp [storeWords, writeWords, nthWord]

theorem readWords_of_cells {a b : Arm64.Memory} {p : BitVec 64}
    (cells : ∀ n : Nat, n < 32 → a.cells (p + BitVec.ofNat 64 n) = b.cells (p + BitVec.ofNat 64 n)) :
    readWords a p = readWords b p := by
  have each (n : Nat) (fits : n + 8 ≤ 32) :
      a.read64 (p + BitVec.ofNat 64 n) = b.read64 (p + BitVec.ofNat 64 n) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (by have := j.isLt; omega)
  have zero := each 0 (by decide)
  have eight := each 8 (by decide)
  have sixteen := each 16 (by decide)
  have twentyFour := each 24 (by decide)
  change a.read64 (p + 0#64) = b.read64 (p + 0#64) at zero
  rw [BitVec.add_zero] at zero
  change a.read64 (p + 8) = b.read64 (p + 8) at eight
  change a.read64 (p + 16) = b.read64 (p + 16) at sixteen
  change a.read64 (p + 24) = b.read64 (p + 24) at twentyFour
  simp only [readWords, zero, eight, sixteen, twentyFour]

def OutsideBody (sp p : BitVec 64) : Prop :=
  64 ≤ (p - (sp - 64#64)).toNat ∧
  32 ≤ (p - sp).toNat ∧ 32 ≤ (p - (sp + 32#64)).toNat

def InputApart (s : Arm64.State) : Prop :=
  ∀ n < 32, OutsideBody s.sp (s.readReg64 .x21 + BitVec.ofNat 64 n)

theorem CallSite.frame_bytes (site : CallSite) (s out : Arm64.State)
    (effect : SerialResult (site.callee s) out) {p : BitVec 64} (outside : OutsideBody s.sp p) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨_, _, outPtr, _, prepSP, prepMem, _⟩ := site.prepare_effect s
  have mem : (site.callee s).mem = s.mem := (site.memory _).trans prepMem
  have sp : (site.callee s).sp = s.sp := (site.enter_stack _).trans prepSP
  have outAddr : (site.callee s).readReg64 .x2 = site.output s :=
    (site.enter_keeps _ (by decide : (2#5 : BitVec 5) ≠ 30#5)).trans outPtr
  have apart : 32 ≤ (p - site.output s).toNat := by
    cases site
    · exact outside.2.1
    · exact outside.2.2
  rw [effect.memory, outAddr, storeWords_eq, writeWords_outside _ _ _ _ _ apart, stackImage, scratch, sp,
    writeWords_outside _ _ _ _ _ outside.1, mem]

theorem CallSite.keeps_input (site : CallSite) (s : Arm64.State)
    (effect : SerialResult (site.callee s) (productCall site s)) (apart : InputApart s) :
    savedInput (productCall site s) = savedInput s := by
  unfold savedInput
  rw [site.keeps_x21]
  apply readWords_of_cells
  intro n hn
  exact site.frame_bytes s _ effect (apart n hn)

end Crypto.X25519.Invert.ARM64
