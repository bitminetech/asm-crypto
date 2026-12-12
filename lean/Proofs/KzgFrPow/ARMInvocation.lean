import Proofs.KzgFrPow.ARMInitialize
import Proofs.KzgFrPow.Canonical
import Proofs.KzgFrInverse.ARMBlockMemory

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrInverse.ARM64 (read_block write_block write_other_word write_other_words)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)

def scratchRegion (s : State) : Region := stackRegion s.sp 192
def saveRegion (s : State) := regionSlice (scratchRegion s) 96 96
def baseCopyRegion (s : State) := regionSlice (scratchRegion s) 32 32
def accumulatorRegion (s : State) := regionSlice (scratchRegion s) 0 32
def baseRegion (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def exponentRegion (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def resultRegion (s : State) : Region := ⟨s.readReg64 .x2, 32⟩
def codeRegion (base : Word) : Region := ⟨base, 260⟩
def multiplyRegion (base : Word) := Crypto.Kzg.FrMul.ARM64.programRegion (productBase base)
def constantsRegion (base : Word) := Crypto.Kzg.FrMul.ARM64.modulusRegion (productBase base)
def oneRegion (base : Word) : Region := ⟨oneAddress base, 32⟩

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (multiplyRegion base).Contains p ∨
    (constantsRegion base).Contains p ∨ (oneRegion base).Contains p ∨
    (baseRegion s).Contains p ∨ (exponentRegion s).Contains p
  exclusive p := (scratchRegion s).Contains p ∨ (resultRegion s).Contains p

structure Invocation (base : Word) where
  cpu : State
  ready : cpu.status = .Running
  pc : cpu.pc = base
  code : (imageAt base .power).CodeLoaded cpu.mem
  multiply : (imageAt base .product).CodeLoaded cpu.mem
  stackAvailable : 192 ≤ cpu.sp.toNat
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (baseRegion cpu).base.toNat % 8 = 0
  exponentAligned : (exponentRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  multiplyValid : (multiplyRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  constantsAligned : (constantsRegion base).base.toNat % 8 = 0
  oneValid : (oneRegion base).Valid
  inputValid : (baseRegion cpu).Valid
  exponentValid : (exponentRegion cpu).Valid
  resultValid : (resultRegion cpu).Valid
  stackShared : ∀ p, (scratchRegion cpu).Contains p → ¬(scope base cpu).shared p
  resultShared : ∀ p, (resultRegion cpu).Contains p → ¬(scope base cpu).shared p
  stackResult : (scratchRegion cpu).Disjoint (resultRegion cpu)
  readInput : ∀ p, (baseRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readExponent : ∀ p, (exponentRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (oneRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (scratchRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeResult : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  canonical : (readLimbs cpu.mem (baseRegion cpu).base).value < modulus
  oneValue : readLimbs cpu.mem (oneRegion base).base = oneWords
  constantsValue : readLimbs cpu.mem (constantsRegion base).base = modulusWords
  inverseValue : cpu.mem.read64 ((constantsRegion base).base + 32#64) = BitVec.ofNat 64 negInverse

theorem Invocation.stackValid {base : Word} (c : Invocation base) : (scratchRegion c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem Invocation.sliceValid {base : Word} (c : Invocation base) (off len : Nat) (fits : off + len ≤ 192) :
    (regionSlice (scratchRegion c.cpu) off len).Valid :=
  regionSlice_valid _ _ _ c.stackValid fits

theorem Invocation.sliceInside {base : Word} (c : Invocation base) (off len : Nat)
    (fits : off + len ≤ 192) (p : Word) :
    (regionSlice (scratchRegion c.cpu) off len).Contains p → (scratchRegion c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid fits p

theorem Invocation.sliceAway {base : Word} (c : Invocation base) (off len : Nat)
    (fits : off + len ≤ 192) (r : Region) (shared : ∀ p, r.Contains p → (scope base c.cpu).shared p) :
    (regionSlice (scratchRegion c.cpu) off len).Disjoint r := by
  intro p hit
  exact c.stackShared p (c.sliceInside off len fits p hit.1) (shared p hit.2)

private theorem save_address (s : State) : (saveRegion s).base = s.sp - 96#64 := by
  change (s.sp - 192#64) + 96#64 = s.sp - 96#64
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.saveGrants {base : Word} (c : Invocation base) : SaveGrants c.cpu := by
  refine ⟨c.stackAligned, c.savedAligned, ?_⟩
  intro i
  rw [← save_address]
  exact caller_region_write _ (saveRegion c.cpu) (c.sliceValid 96 96 (by decide))
    (fun p hit => c.writeStack p (c.sliceInside 96 96 (by decide) p hit)) _ _ (by
      change 8 * i.val + 8 ≤ 96
      have := i.isLt
      omega)

theorem Invocation.inputGrants {base : Word} (c : Invocation base) : InputGrants c.cpu := by
  let source := baseRegion c.cpu
  let target := baseCopyRegion c.cpu
  have targetBase : target.base = powerLocals c.cpu + 32#64 := rfl
  have extent : target.Valid := c.sliceValid 32 32 (by decide)
  have apart : target.Disjoint source :=
    c.sliceAway 32 32 (by decide) source (fun _ hit => .inr (.inr (.inr (.inr (.inl hit)))))
  have read := read_block _ source c.inputValid c.readInput (by exact Nat.le_refl _)
  have write := write_block _ target extent
    (fun p hit => c.writeStack p (c.sliceInside 32 32 (by decide) p hit)) (by exact Nat.le_refl _)
  refine ⟨c.saveGrants, c.inputValid, extent, fun p hit => apart p ⟨hit.2, hit.1⟩, ?_, ?_⟩
  · exact ⟨writeWords_canRead _ _ _ _ _ _ read.first, writeWords_canRead _ _ _ _ _ _ read.second,
      writeWords_canRead _ _ _ _ _ _ read.third, writeWords_canRead _ _ _ _ _ _ read.fourth⟩
  · rw [← targetBase]
    exact ⟨by simpa [frameMem, writeWords_canWrite] using write.first,
      by simpa [frameMem, writeWords_canWrite] using write.second,
      by simpa [frameMem, writeWords_canWrite] using write.third,
      by simpa [frameMem, writeWords_canWrite] using write.fourth⟩


theorem Invocation.initialGrants {base : Word} (c : Invocation base) : InitialGrants c.cpu := by
  let one := oneRegion base
  let copy := baseCopyRegion c.cpu
  let acc := accumulatorRegion c.cpu
  let save := saveRegion c.cpu
  have before := after_input c.cpu c.inputGrants
  have onePC : oneAddress c.cpu.pc = one.base := by rw [c.pc]; rfl
  have sp : acc.base = powerLocals c.cpu := by change powerLocals c.cpu + 0#64 = _; exact BitVec.add_zero _
  have copyBase : copy.base = powerLocals c.cpu + 32#64 := rfl
  have oneShared (p : Word) (hit : one.Contains p) : (scope base c.cpu).shared p := .inr (.inr (.inr (.inl hit)))
  have copyOne := c.sliceAway 32 32 (by decide) one oneShared
  have accOne := c.sliceAway 0 32 (by decide) one oneShared
  have saveOne := c.sliceAway 96 96 (by decide) one oneShared
  have image : (afterInput c.cpu).mem = writeLimbs (frameMem c.cpu 96) copy.base
    (readLimbs (frameMem c.cpu 96) (baseRegion c.cpu).base) := by
    rw [before.mem, copyBase]
    rfl
  have readable := read_block _ one c.oneValid c.readOne (by exact Nat.le_refl _)
  have writable := write_block _ acc (c.sliceValid 0 32 (by decide))
    (fun p hit => c.writeStack p (c.sliceInside 0 32 (by decide) p hit)) (by exact Nat.le_refl _)
  refine ⟨c.inputGrants, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [onePC]; exact c.oneValid
  · rw [← sp]; exact c.sliceValid 0 32 (by decide)
  · rw [onePC, ← sp]; exact fun p hit => accOne p ⟨hit.2, hit.1⟩
  · rw [onePC, image]
    exact ⟨writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ readable.first),
      writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ readable.second),
      writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ readable.third),
      writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ readable.fourth)⟩
  · rw [← sp, image]
    exact ⟨by simpa [writeLimbs, frameMem, writeWords_canWrite] using writable.first,
      by simpa [writeLimbs, frameMem, writeWords_canWrite] using writable.second,
      by simpa [writeLimbs, frameMem, writeWords_canWrite] using writable.third,
      by simpa [writeLimbs, frameMem, writeWords_canWrite] using writable.fourth⟩
  · rw [onePC, image, writeLimbs]
    have copied := write_other_words (frameMem c.cpu 96)
      (wordAt (readLimbs (frameMem c.cpu 96) (baseRegion c.cpu).base)) 4 copy one rfl
      (c.sliceValid 32 32 (by decide)) c.oneValid copyOne (by exact Nat.le_refl _)
    have saved := write_other_words c.cpu.mem (fun i => c.cpu.readReg64 (savedRegister i)) 12 save one
      rfl (c.sliceValid 96 96 (by decide)) c.oneValid saveOne (by exact Nat.le_refl _)
    rw [save_address] at saved
    exact copied.trans (saved.trans c.oneValue)

theorem Invocation.initialMemory {base : Word} (c : Invocation base) :
    (initialized c.cpu).mem = writeLimbs
      (writeLimbs (frameMem c.cpu 96) (baseCopyRegion c.cpu).base
        (readLimbs (frameMem c.cpu 96) (baseRegion c.cpu).base))
      (accumulatorRegion c.cpu).base oneWords := by
  rw [(initialization_result c.cpu c.initialGrants).2.2.2.2.2.2, (after_input c.cpu c.inputGrants).mem]
  change writeLimbs _ (powerLocals c.cpu) _ = writeLimbs _ (powerLocals c.cpu + 0#64) _
  rw [BitVec.add_zero]
  rfl

theorem Invocation.initialRead {base : Word} (c : Invocation base) (p : Word) (bytes : Nat)
    (granted : c.cpu.mem.canRead p bytes = true) : (initialized c.cpu).mem.canRead p bytes = true := by
  rw [c.initialMemory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ granted))

theorem Invocation.initialWrite {base : Word} (c : Invocation base) (p : Word) (bytes : Nat) :
    (initialized c.cpu).mem.canWrite p bytes = c.cpu.mem.canWrite p bytes := by
  rw [c.initialMemory]
  simp only [writeLimbs, frameMem, writeWords_canWrite]

theorem Invocation.initialStatic {base : Word} (c : Invocation base) (r : Region) (valid : r.Valid)
    (shared : ∀ p, r.Contains p → (scope base c.cpu).shared p) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (initialized c.cpu).mem.read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  let source := readLimbs (frameMem c.cpu 96) (baseRegion c.cpu).base
  rw [c.initialMemory]
  have acc := write_other_word (writeLimbs (frameMem c.cpu 96) (baseCopyRegion c.cpu).base source)
    (wordAt oneWords) 4 (accumulatorRegion c.cpu) r rfl (c.sliceValid 0 32 (by decide))
    valid (c.sliceAway 0 32 (by decide) r shared) off fits
  have copy := write_other_word (frameMem c.cpu 96)
    (wordAt source) 4 (baseCopyRegion c.cpu) r rfl (c.sliceValid 32 32 (by decide))
    valid (c.sliceAway 32 32 (by decide) r shared) off fits
  have save := write_other_word c.cpu.mem (fun i => c.cpu.readReg64 (savedRegister i)) 12
    (saveRegion c.cpu) r rfl (c.sliceValid 96 96 (by decide))
    valid (c.sliceAway 96 96 (by decide) r shared) off fits
  rw [save_address] at save
  exact acc.trans (copy.trans save)

end Crypto.Kzg.FrPow.ARM64
