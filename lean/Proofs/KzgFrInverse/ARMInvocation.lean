import Proofs.KzgFrInverse.ARMPowerRun

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)

def totalStack (s : State) : Region := ⟨s.sp - 256#64, 256⟩
def inverseSave (s : State) : Region := subregion (totalStack s) 160 96
def nestedStack (s : State) : Region := subregion (totalStack s) 0 160
def inverseCode (base : Word) : Region := ⟨base, 64⟩
def powerCode (base : Word) : Region := ⟨powerBase base, 236⟩
def productCode (base : Word) : Region := Crypto.Kzg.FrMul.ARM64.programRegion (productBase base)
def linkedOne (base : Word) : Region := ⟨oneAddress (powerBase base), 32⟩
def linkedExponent (base : Word) : Region := ⟨exponentBase base, 32⟩

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (inverseCode base).Contains p ∨ (powerCode base).Contains p ∨ (productCode base).Contains p ∨
    (linkedOne base).Contains p ∨ (linkedExponent base).Contains p ∨ (poolRegion base).Contains p ∨
    ((sourceArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (totalStack s).Contains p ∨ (outputArea s).Contains p

structure Invocation (base : Word) where
  cpu : State
  alive : cpu.status = .Running
  pc : cpu.pc = base
  code : (imageAt base .inverse).CodeLoaded cpu.mem
  power : (imageAt base .power).CodeLoaded cpu.mem
  product : (imageAt base .product).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  ownStackAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  nestedSaveAligned : (cpu.sp - 192#64) &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  stack : (totalStack cpu).Valid
  source : (sourceArea cpu).Valid
  output : (outputArea cpu).Valid
  one : (linkedOne base).Valid
  exponent : (linkedExponent base).Valid
  pool : (poolRegion base).Valid
  stackSource : (totalStack cpu).Disjoint (sourceArea cpu)
  stackOutput : (totalStack cpu).Disjoint (outputArea cpu)
  stackOne : (totalStack cpu).Disjoint (linkedOne base)
  stackExponent : (totalStack cpu).Disjoint (linkedExponent base)
  stackModulus : (totalStack cpu).Disjoint (poolRegion base)
  stackWrite : ∀ p, (totalStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (totalStack cpu).Contains p → cpu.mem.canRead p 1 = true
  sourceRead : ∀ p, (sourceArea cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  oneRead : ∀ p, (linkedOne base).Contains p → cpu.mem.canRead p 1 = true
  exponentRead : ∀ p, (linkedExponent base).Contains p → cpu.mem.canRead p 1 = true
  modulusRead : ∀ p, (poolRegion base).Contains p → cpu.mem.canRead p 1 = true
  oneMatch : readLimbs cpu.mem (linkedOne base).base = oneWords
  exponentMatch : ∀ i, i < 4 →
    cpu.mem.read64 ((linkedExponent base).base + BitVec.ofNat 64 (8 * i)) = exponentWord i
  modulusMatch : readLimbs cpu.mem (poolRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolRegion base).base + 32#64) = BitVec.ofNat 64 negInverse
  canonical : (readLimbs cpu.mem (sourceArea cpu).base).value < modulus
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem save_base (s : State) : (inverseSave s).base = s.sp - 96#64 := by
  change s.sp - 256#64 + 160#64 = s.sp - 96#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem inner_base (s : State) : localArea (enteredPower s) = nestedStack s := by
  have sp := (power_entry_registers s).2.2.2.1
  change (⟨(enteredPower s).sp - 160#64, 160⟩ : Region) = ⟨s.sp - 256#64 + 0#64, 160⟩
  rw [sp, BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem Invocation.save_valid {base : Word} (c : Invocation base) : (inverseSave c.cpu).Valid :=
  subregion_valid c.stack (by change 256 ≤ 256; decide)

theorem Invocation.frame_grants {base : Word} (c : Invocation base) : SaveGrants c.cpu := by
  refine ⟨c.stackAligned, c.ownStackAligned, ?_⟩
  intro i
  rw [← save_base]
  exact caller_region_write _ _ c.save_valid (fun p h =>
    c.stackWrite p (subregion_member c.stack (by change 256 ≤ 256; decide) h)) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem Invocation.enter {base : Word} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (enteredPower c.cpu) :=
  inverse_entry_path c.cpu c.frame_grants c.pc c.alive c.code

namespace Invocation

variable {base : Word} (c : Invocation base)

theorem read_after_save (p : Word) (width : Nat) (allow : c.cpu.mem.canRead p width = true) :
    (enteredPower c.cpu).mem.canRead p width = true := by
  rw [(power_entry_registers c.cpu).2.2.1]
  exact writeWords_canRead _ _ _ _ _ _ allow

theorem write_after_save (p : Word) (width : Nat) :
    (enteredPower c.cpu).mem.canWrite p width = c.cpu.mem.canWrite p width := by
  rw [(power_entry_registers c.cpu).2.2.1, frameMem, writeWords_canWrite]

theorem limbs_after_save (region : Region) (valid : region.Valid) (outside : (totalStack c.cpu).Disjoint region)
    (size : 32 ≤ region.bytes) :
    readLimbs (enteredPower c.cpu).mem region.base = readLimbs c.cpu.mem region.base := by
  rw [(power_entry_registers c.cpu).2.2.1]
  have apart : (inverseSave c.cpu).Disjoint region := fun p h => outside p
      ⟨subregion_member c.stack (by change 256 ≤ 256; decide) h.1, h.2⟩
  have held := write_other_words c.cpu.mem (fun i => c.cpu.readReg64 (savedRegister i)) 12
    (inverseSave c.cpu) region rfl c.save_valid valid apart size
  rw [save_base] at held
  exact held

theorem word_after_save (region : Region) (valid : region.Valid) (outside : (totalStack c.cpu).Disjoint region)
    (off : Nat) (size : off + 8 ≤ region.bytes) :
    (enteredPower c.cpu).mem.read64 (region.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (region.base + BitVec.ofNat 64 off) := by
  rw [(power_entry_registers c.cpu).2.2.1]
  have apart : (inverseSave c.cpu).Disjoint region := fun p h => outside p
      ⟨subregion_member c.stack (by change 256 ≤ 256; decide) h.1, h.2⟩
  have held := write_other_word c.cpu.mem (fun i => c.cpu.readReg64 (savedRegister i)) 12
    (inverseSave c.cpu) region rfl c.save_valid valid apart off size
  rw [save_base] at held
  exact held

theorem inner_disjoint {region : Region} (outside : (totalStack c.cpu).Disjoint region) :
    (localArea (enteredPower c.cpu)).Disjoint region := by
  rw [inner_base]
  intro p h
  exact outside p ⟨subregion_member c.stack (by change 160 ≤ 256; decide) h.1, h.2⟩

theorem inner_inputs : PowerInputs base (enteredPower c.cpu) := by
  let t := enteredPower c.cpu
  rcases power_entry_registers c.cpu with ⟨state, pc, mem, stack, dst, src, exp, _⟩
  have tPC : t.pc = powerBase base := pc.trans (congrArg powerBase c.pc)
  have tExp : t.readReg64 .x2 = exponentBase base := exp.trans (congrArg exponentBase c.pc)
  have srcRegion : sourceArea t = sourceArea c.cpu := congrArg (fun p => (⟨p, 32⟩ : Region)) src
  have dstRegion : outputArea t = outputArea c.cpu := congrArg (fun p => (⟨p, 32⟩ : Region)) dst
  have oneRegion : literalOne t = linkedOne base := congrArg (fun p => (⟨oneAddress p, 32⟩ : Region)) tPC
  have expRegion : literalExponent t = linkedExponent base := congrArg (fun p => (⟨p, 32⟩ : Region)) tExp
  obtain ⟨_, path⟩ := c.enter
  have stackValid : (localArea t).Valid := by rw [inner_base]; exact subregion_valid c.stack (by change 160 ≤ 256; decide)
  refine ⟨state.trans c.alive, tPC, path.keeps_code c.power, path.keeps_code c.product, ?_, ?_, stackValid,
    srcRegion.symm ▸ c.source, dstRegion.symm ▸ c.output, oneRegion.symm ▸ c.one, expRegion.symm ▸ c.exponent, c.pool,
    ?_, ?_, ?_, ?_, c.inner_disjoint c.stackModulus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold State.spAligned
    rw [stack, c.ownStackAligned]
    rfl
  · rw [stack, BitVec.sub_sub]
    exact c.nestedSaveAligned
  · rw [srcRegion]; exact c.inner_disjoint c.stackSource
  · rw [dstRegion]; exact c.inner_disjoint c.stackOutput
  · rw [oneRegion]; exact c.inner_disjoint c.stackOne
  · rw [expRegion]; exact c.inner_disjoint c.stackExponent
  · intro p h
    rw [c.write_after_save]
    rw [inner_base] at h
    exact c.stackWrite p (subregion_member c.stack (by change 160 ≤ 256; decide) h)
  · intro p h
    rw [inner_base] at h
    exact c.read_after_save p _ (c.stackRead p (subregion_member c.stack (by change 160 ≤ 256; decide) h))
  · intro p h
    rw [srcRegion] at h
    exact c.read_after_save p _ (c.sourceRead p h)
  · intro p h
    rw [dstRegion] at h
    exact (c.write_after_save p _).trans (c.outputWrite p h)
  · intro p h
    rw [oneRegion] at h
    exact c.read_after_save p _ (c.oneRead p h)
  · intro p h
    rw [expRegion] at h
    exact c.read_after_save p _ (c.exponentRead p h)
  · intro p h
    exact c.read_after_save p _ (c.modulusRead p h)
  · rw [oneRegion]
    exact (c.limbs_after_save _ c.one c.stackOne (by change 32 ≤ 32; decide)).trans c.oneMatch
  · intro i range
    rw [expRegion]
    exact (c.word_after_save _ c.exponent c.stackExponent _ (by change 8 * i + 8 ≤ 32; omega)).trans (c.exponentMatch i range)
  · exact (c.limbs_after_save _ c.pool c.stackModulus (by change 32 ≤ 40; decide)).trans c.modulusMatch
  · exact (c.word_after_save _ c.pool c.stackModulus 32 (by change 40 ≤ 40; decide)).trans c.inverseMatch
  · rw [srcRegion, c.limbs_after_save _ c.source c.stackSource (by change 32 ≤ 32; decide)]
    exact c.canonical

end Invocation

end Crypto.Kzg.FrInverse.ARM64
