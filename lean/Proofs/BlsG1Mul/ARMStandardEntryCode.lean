import Proofs.BlsG1Mul.ARMStandardEntryInputs

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice_inside)

structure EntryCode (base : Word) (s : State) : Prop where
  doubleLoaded : BlsG1Double.Standard.ARM64.ImagesLoaded (doubleBase base) s
  doubleValid : ∀ i, (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) i).Valid
  doubleAway : ∀ i, (outerStack s).Disjoint (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) i)
  doublePoolValid : ∀ op, (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).Valid
  doublePoolAway : ∀ op, (outerStack s).Disjoint (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op)
  doublePoolRead : ∀ op a, (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).Contains a → s.mem.canRead a 1 = true
  doubleModulus : ∀ op, readWords s.mem (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).base = BlsFpNeg.modulusWords
  doubleInverse : s.mem.read64 ((BlsG1Double.Standard.ARM64.constantPool (doubleBase base) .mul).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  addLoaded : BlsG1Add.Standard.ARM64.ImagesLoaded (addBase base) s
  addValid : ∀ i, (BlsG1Add.Standard.ARM64.imageRegion (addBase base) i).Valid
  addAway : ∀ i, (outerStack s).Disjoint (BlsG1Add.Standard.ARM64.imageRegion (addBase base) i)
  addPoolValid : ∀ op, (BlsG1Add.Standard.ARM64.constantPool (addBase base) op).Valid
  addPoolAway : ∀ op, (outerStack s).Disjoint (BlsG1Add.Standard.ARM64.constantPool (addBase base) op)
  addPoolRead : ∀ op a, (BlsG1Add.Standard.ARM64.constantPool (addBase base) op).Contains a → s.mem.canRead a 1 = true
  addModulus : ∀ op, readWords s.mem (BlsG1Add.Standard.ARM64.constantPool (addBase base) op).base = BlsFpNeg.modulusWords
  addInverse : s.mem.read64 ((BlsG1Add.Standard.ARM64.constantPool (addBase base) .mul).base+48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  oneValid : (BlsG1Add.Standard.ARM64.onePool (addBase base)).Valid
  oneAway : (outerStack s).Disjoint (BlsG1Add.Standard.ARM64.onePool (addBase base))
  oneRead : ∀ a, (BlsG1Add.Standard.ARM64.onePool (addBase base)).Contains a → s.mem.canRead a 1 = true
  one : (readWords s.mem (BlsG1Add.Standard.ARM64.onePool (addBase base)).base).value = 2^384 % BlsFpNeg.modulus

theorem capture_pool_word {base : Word} {s : State} (mem : EntryMemory base s)
    (cap : Capture s (captured s)) {pool : Region} (valid : pool.Valid)
    (away : (outerStack s).Disjoint pool) (offset : Nat) (fits : offset+8 ≤ pool.bytes) :
    (captured s).mem.read64 (pool.base+BitVec.ofNat 64 offset) = s.mem.read64 (pool.base+BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells; intro i
  apply capture_outside mem cap
  intro h; apply away _ ⟨h,?_⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset pool valid _ (by have := i.isLt; omega)

theorem capture_pool_words {base : Word} {s : State} (mem : EntryMemory base s)
    (cap : Capture s (captured s)) {pool : Region} (valid : pool.Valid)
    (away : (outerStack s).Disjoint pool) (fits : 48 ≤ pool.bytes) :
    readWords (captured s).mem pool.base = readWords s.mem pool.base := by
  have h (off : Nat) (bound : off+8 ≤ 48) := capture_pool_word mem cap valid away off (bound.trans fits)
  have first : (captured s).mem.read64 pool.base = s.mem.read64 pool.base := by simpa using h 0 (by decide)
  have second := h 8 (by decide)
  have third := h 16 (by decide)
  have fourth := h 24 (by decide)
  have fifth := h 32 (by decide)
  have sixth := h 40 (by decide)
  change BlsFpNeg.Words.mk ((captured s).mem.read64 pool.base) ((captured s).mem.read64 (pool.base+8#64))
      ((captured s).mem.read64 (pool.base+16#64)) ((captured s).mem.read64 (pool.base+24#64))
      ((captured s).mem.read64 (pool.base+32#64)) ((captured s).mem.read64 (pool.base+40#64)) = _
  rw [first,second,third,fourth,fifth,sixth]
  rfl

theorem entry_code {base : Word} {s : State} (mem : EntryMemory base s) (code : EntryCode base s)
    (cap : Capture s (captured s))
    (path : LinkedExecution base s (Crypto.HMACSHA256.ARM64.decodedEvents capture s) (captured s)) :
    DoubleCode base (captured s) ∧ AddCode base (captured s) := by
  have inside (a : Word) (hit : (activeStack (captured s)).Contains a) : (outerStack s).Contains a := by
    rw [captured_active_slice s (captured s) cap.stack] at hit
    exact slice_inside _ _ _ mem.stackValid (by change _ ≤ 1952; decide) (by decide) a hit
  constructor
  · refine ⟨fun i => path.keeps_code (code.doubleLoaded i),code.doubleValid,code.doublePoolValid,
      fun i a h => code.doubleAway i a ⟨inside a h.1,h.2⟩,
      fun op a h => code.doublePoolAway op a ⟨inside a h.1,h.2⟩,
      fun op a h => path.keeps_read a 1 (code.doublePoolRead op a h),?_,?_⟩
    · intro op
      exact (capture_pool_words mem cap (code.doublePoolValid op) (code.doublePoolAway op) (by cases op <;> simp [BlsG1Double.Standard.ARM64.constantPool])).trans (code.doubleModulus op)
    · exact (capture_pool_word mem cap (code.doublePoolValid .mul) (code.doublePoolAway .mul) 48 (by change 48+8 ≤ 56; decide)).trans code.doubleInverse
  · refine ⟨fun i => path.keeps_code (code.addLoaded i),code.addValid,code.addPoolValid,code.oneValid,
      fun i a h => code.addAway i a ⟨inside a h.1,h.2⟩,
      fun op a h => code.addPoolAway op a ⟨inside a h.1,h.2⟩,
      fun a h => code.oneAway a ⟨inside a h.1,h.2⟩,
      fun op a h => path.keeps_read a 1 (code.addPoolRead op a h),
      fun a h => path.keeps_read a 1 (code.oneRead a h),?_,?_,?_⟩
    · intro op
      exact (capture_pool_words mem cap (code.addPoolValid op) (code.addPoolAway op) (by cases op <;> simp [BlsG1Add.Standard.ARM64.constantPool])).trans (code.addModulus op)
    · exact (congrArg BlsFpNeg.Words.value (capture_pool_words mem cap code.oneValid code.oneAway (by change 48 ≤ 48; decide))).trans code.one
    · exact (capture_pool_word mem cap (code.addPoolValid .mul) (code.addPoolAway .mul) 48 (by change 48+8 ≤ 56; decide)).trans code.addInverse

#print axioms entry_code
end Crypto.BlsG1Mul.ARM64.Standard
