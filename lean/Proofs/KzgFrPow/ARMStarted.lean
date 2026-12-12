import Proofs.KzgFrPow.ARMRoundState
import Proofs.KzgFrPow.WordLayout

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion_aligned regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrInverse.ARM64 (written_limbs write_limbs_other write_other_words exponentAddress)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

def exponentAt (s : State) : ExponentWords := .ofNat (readLimbs s.mem (exponentRegion s).base).value

theorem exponent_at_word (s : State) (i : Nat) (fit : i < 4) :
    s.mem.read64 ((exponentRegion s).base + BitVec.ofNat 64 (8 * i)) = (exponentAt s).word i := by
  change _ = limb (readLimbs s.mem (exponentRegion s).base).value i
  rw [value_limb _ i fit]
  interval_cases i <;> simp [readLimbs, limbAt]

theorem Invocation.exponent_fits {base : Word} (c : Invocation base) : (exponentAt c.cpu).value < 2 ^ 256 :=
  limbs_fit (readLimbs c.cpu.mem (exponentRegion c.cpu).base)

theorem Invocation.startedPath {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (initialized c.cpu) :=
  initialization_path _ c.initialGrants c.pc c.code c.ready

theorem Invocation.started {base : Word} (c : Invocation base) :
    RoundState base (exponentAt c.cpu) (initialized c.cpu) := by
  let s := c.cpu
  let t := initialized s
  have facts := initialization_result s c.initialGrants
  have sp : t.sp = powerLocals s := facts.2.1
  have ep : t.readReg64 .x20 = s.readReg64 .x1 := facts.2.2.2.2.2.1
  have localSlots : activeScratch t = regionSlice (scratchRegion s) 0 96 := by
    change (⟨t.sp, 96⟩ : Region) = ⟨powerLocals s + 0#64, 96⟩
    rw [sp, BitVec.add_zero]
  have expRegion : exponentBuffer t = exponentRegion s := by simp only [exponentBuffer, exponentRegion, ep]
  have fixConstant p (inRegion : (constantsRegion base).Contains p) : (scope base s).shared p :=
    .inr (.inr (.inl inRegion))
  have fixExponent p (inRegion : (exponentRegion s).Contains p) : (scope base s).shared p :=
    .inr (.inr (.inr (.inr (.inr inRegion))))
  have alignment : t.spAligned = true := by
    have numeric := congrArg BitVec.toNat (eq_of_beq c.stackAligned)
    rw [BitVec.toNat_and] at numeric
    have aligned : s.sp.toNat % 16 = 0 :=
      (Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4).symm.trans numeric
    have localAligned : (powerLocals s).toNat % 16 = 0 :=
      stackRegion_aligned s.sp 192 aligned (by decide) c.stackAvailable
    change (t.sp &&& 15#64 == 0#64) = true
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, sp]
    exact (Nat.and_two_pow_sub_one_eq_mod (powerLocals s).toNat 4).trans localAligned
  have constantWords : readLimbs t.mem (constantsRegion base).base = readLimbs s.mem (constantsRegion base).base := by
    change readLimbs t.mem (constantsRegion base).base = readLimbs s.mem (constantsRegion base).base
    have each (off : Nat) (fits : off + 8 ≤ 40) :=
      c.initialStatic (constantsRegion base) c.constantsValid fixConstant off fits
    have low := each 0 (by decide)
    change t.mem.read64 ((constantsRegion base).base + 0#64) =
      s.mem.read64 ((constantsRegion base).base + 0#64) at low
    rw [BitVec.add_zero] at low
    let address := (constantsRegion base).base
    have low' : t.mem.read64 address = s.mem.read64 address := low
    have second : t.mem.read64 (address + 8#64) = s.mem.read64 (address + 8#64) := each 8 (by decide)
    have third : t.mem.read64 (address + 16#64) = s.mem.read64 (address + 16#64) := each 16 (by decide)
    have top : t.mem.read64 (address + 24#64) = s.mem.read64 (address + 24#64) := each 24 (by decide)
    change readLimbs t.mem address = readLimbs s.mem address
    simp only [readLimbs, low', second, third, top]
  have memory : RoundMemory base t := by
    refine ⟨localSlots.symm ▸ c.sliceValid 0 96 (by decide), ?_, ?_, c.constantsValid,
      localSlots.symm ▸ c.sliceAway 0 96 (by decide) _ fixConstant, ?_, constantWords.trans c.constantsValue, ?_⟩
    · intro p hit
      exact c.initialRead _ _ (c.readStack p (c.sliceInside 0 96 (by decide) p (localSlots ▸ hit)))
    · intro p hit
      rw [show t.mem.canWrite p 1 = s.mem.canWrite p 1 from c.initialWrite _ _]
      exact c.writeStack p (c.sliceInside 0 96 (by decide) p (localSlots ▸ hit))
    · intro p hit
      exact c.initialRead _ _ (c.readConstants p hit)
    · exact (c.initialStatic (constantsRegion base) c.constantsValid fixConstant 32 (by change 40 ≤ 40; decide)).trans
        c.inverseValue
  have exponent : ExponentMemory t (exponentAt s) := by
    constructor <;> intro i fit
    · rw [exponentAddress, ep]
      apply c.initialRead
      exact caller_region_read _ (exponentRegion s) c.exponentValid c.readExponent _ _ (by change 8 * (i / 64) + 8 ≤ 32; omega)
    · rw [exponentAddress, ep]
      exact (c.initialStatic (exponentRegion s) c.exponentValid fixExponent _ (by change 8 * (i / 64) + 8 ≤ 32; omega)).trans
        (exponent_at_word _ _ (by omega))
  obtain ⟨_, path⟩ := c.startedPath
  exact ⟨memory, exponent, expRegion.symm ▸ c.exponentValid,
    expRegion.symm ▸ localSlots.symm ▸ c.sliceAway 0 96 (by decide) _ fixExponent,
    alignment, facts.2.2.1.trans c.ready, path.keeps_code c.code, path.keeps_code c.multiply⟩

theorem Invocation.startedValues {base : Word} (c : Invocation base) :
    readLimbs (initialized c.cpu).mem (slot (initialized c.cpu) 0).base = oneWords ∧
      readLimbs (initialized c.cpu).mem (slot (initialized c.cpu) 32).base =
        readLimbs c.cpu.mem (baseRegion c.cpu).base := by
  let s := c.cpu
  let t := initialized s
  let acc := accumulatorRegion s
  let copy := baseCopyRegion s
  let saved := saveRegion s
  let words := readLimbs (frameMem s 96) (baseRegion s).base
  have sp : t.sp = powerLocals s := (initialization_result s c.initialGrants).2.1
  have accAddr : (slot t 0).base = acc.base := by simp only [slot, activeScratch, sp]; rfl
  have copyAddr : (slot t 32).base = copy.base := by simp only [slot, activeScratch, sp]; rfl
  have accApart : acc.Disjoint copy :=
    regionSlices_disjoint (scratchRegion s) 0 32 32 32 c.stackValid (by decide) (by change 64 ≤ 192; decide)
  have savedApart : saved.Disjoint (baseRegion s) := c.sliceAway 96 96 (by decide) _
    (fun _ hit => .inr (.inr (.inr (.inr (.inl hit)))))
  have savedBase : saved.base = s.sp - 96#64 := by
    change s.sp - 192#64 + 96#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have rawSaved := write_other_words s.mem (fun i => s.readReg64 (savedRegister i)) 12
    saved (baseRegion s) rfl (c.sliceValid 96 96 (by decide)) c.inputValid savedApart (by exact Nat.le_refl _)
  rw [savedBase] at rawSaved
  rw [accAddr, copyAddr, c.initialMemory, written_limbs]
  exact ⟨rfl, (write_limbs_other _ _ acc copy rfl (c.sliceValid 0 32 (by decide))
    (c.sliceValid 32 32 (by decide)) accApart (by exact Nat.le_refl _)).trans ((written_limbs _ _ words).trans rawSaved)⟩

end Crypto.Kzg.FrPow.ARM64
