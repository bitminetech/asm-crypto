import Proofs.KzgFrInverse.ARMInitialGrants

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs ReadBlock WriteBlock)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd (Words)

namespace PowerInputs

variable {base : Word} {s : State} {e : ExponentWords}

theorem init_memory (a : PowerInputs base s e) :
    (initialized s).mem = writeLimbs
      (writeLimbs (frameMem s 96) (powerLocals s + 32#64) (readLimbs (frameMem s 96) (s.readReg64 .x1)))
      (powerLocals s) oneWords := by
  rw [(initialization_result s a.initialization).2.2.2.2.2.2, (after_input s a.before_copy).mem]

theorem init_read (a : PowerInputs base s e) (p : Word) (bytes : Nat)
    (old : s.mem.canRead p bytes = true) : (initialized s).mem.canRead p bytes = true := by
  rw [a.init_memory]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ old))

theorem init_write_eq (a : PowerInputs base s e) (p : Word) (bytes : Nat) :
    (initialized s).mem.canWrite p bytes = s.mem.canWrite p bytes := by
  rw [a.init_memory]
  simp only [writeLimbs, frameMem, writeWords_canWrite]

theorem static_limbs (a : PowerInputs base s e) (region : Region) (valid : region.Valid)
    (outside : (localArea s).Disjoint region) (fits : 32 ≤ region.bytes) :
    readLimbs (initialized s).mem region.base = readLimbs s.mem region.base := by
  let source := readLimbs (frameMem s 96) (s.readReg64 .x1)
  rw [a.init_memory]
  have zero := write_limbs_other (writeLimbs (frameMem s 96) (localCopy s).base source) oneWords
    (localAcc s) region rfl a.acc_valid valid (a.disjoint outside 0 32 (by decide)) fits
  have one := write_limbs_other (frameMem s 96) source (localCopy s) region
    rfl a.copy_valid valid (a.disjoint outside 32 32 (by decide)) fits
  rw [local_acc_base, local_copy_base] at zero
  rw [local_copy_base] at one
  exact zero.trans (one.trans (a.preserve_saved_write valid outside fits))

theorem static_word (a : PowerInputs base s e) (region : Region) (valid : region.Valid)
    (outside : (localArea s).Disjoint region) (off : Nat) (fits : off + 8 ≤ region.bytes) :
    (initialized s).mem.read64 (region.base + BitVec.ofNat 64 off) =
      s.mem.read64 (region.base + BitVec.ofNat 64 off) := by
  let source := readLimbs (frameMem s 96) (s.readReg64 .x1)
  rw [a.init_memory]
  have zero := write_read_other (writeLimbs (frameMem s 96) (localCopy s).base source) oneWords
    (localAcc s) region rfl a.acc_valid valid (a.disjoint outside 0 32 (by decide)) off fits
  have one := write_read_other (frameMem s 96) source (localCopy s) region
    rfl a.copy_valid valid (a.disjoint outside 32 32 (by decide)) off fits
  have two := write_other_word s.mem (fun i => s.readReg64 (savedRegister i)) 12 (localSave s) region
    rfl a.saved_valid valid (a.disjoint outside 64 96 (by decide)) off fits
  rw [local_acc_base, local_copy_base] at zero
  rw [local_copy_base] at one
  rw [local_save_base] at two
  exact zero.trans (one.trans two)

private theorem copied_words (m : Arm64.Memory) (acc copy : Region) (source : Words)
    (validAcc : acc.Valid) (validCopy : copy.Valid) (accWidth : acc.bytes = 32) (copyWidth : 32 ≤ copy.bytes)
    (apart : acc.Disjoint copy) :
    readLimbs (writeLimbs (writeLimbs m copy.base source) acc.base oneWords) copy.base = source :=
  (write_limbs_other _ _ _ _ accWidth validAcc validCopy apart copyWidth).trans (written_limbs _ _ _)

attribute [local irreducible] initialized afterInput

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem copied (a : PowerInputs base s e) :
    copyValue (initialized s) = (readLimbs s.mem (s.readReg64 .x1)).value := by
  have sp := (initialization_result s a.initialization).2.1
  let source := readLimbs (frameMem s 96) (s.readReg64 .x1)
  have apart : (localAcc s).Disjoint (localCopy s) :=
    subregions_disjoint a.stack (by change 64 ≤ 160; decide) (by decide)
  have rawCopy := copied_words (frameMem s 96) (localAcc s) (localCopy s) source
    a.acc_valid a.copy_valid rfl (by change 32 ≤ 32; decide) apart
  let plan := fun (copy acc : Word) => writeLimbs (writeLimbs (frameMem s 96) copy source) acc oneWords
  have agreed : plan (powerLocals s + 32#64) (powerLocals s) = plan (localCopy s).base (localAcc s).base :=
    congrArg₂ plan (local_copy_base s).symm (local_acc_base s).symm
  have wrote : (initialized s).mem = plan (localCopy s).base (localAcc s).base := a.init_memory.trans agreed
  have pointer : (initialized s).sp + 32#64 = (localCopy s).base :=
    (congrArg (· + 32#64) sp).trans (local_copy_base s).symm
  have words : readLimbs (initialized s).mem ((initialized s).sp + 32#64) = source :=
    (congrArg₂ readLimbs wrote pointer).trans rawCopy
  have savedWords : source = readLimbs s.mem (s.readReg64 .x1) :=
    a.preserve_saved_write (src := sourceArea s) a.source a.stackSource (by change 32 ≤ 32; decide)
  exact congrArg Words.value (words.trans savedWords)

theorem exponent_ready (a : PowerInputs base s e) : ExponentMemory (initialized s) e := by
  have exp := (initialization_result s a.initialization).2.2.2.2.2.1
  constructor
  · intro index bound
    rw [exponentAddress, exp]
    apply a.init_read
    exact caller_region_read _ _ a.exponent a.exponentRead _ _ (by change 8 * (index / 64) + 8 ≤ 32; omega)
  · intro index bound
    rw [exponentAddress, exp]
    exact (a.static_word (literalExponent s) a.exponent a.stackExponent _
      (by change 8 * (index / 64) + 8 ≤ 32; omega)).trans (a.exponentMatch _ (by omega))

theorem iteration_grants (a : PowerInputs base s e) : RoundResources base (initialized s) e := by
  let t := initialized s
  have init := initialization_result s a.initialization
  have sp : t.sp = powerLocals s := init.2.1
  have exp : t.readReg64 .x20 = s.readReg64 .x2 := init.2.2.2.2.2.1
  obtain ⟨_, path⟩ := initialization_path s a.initialization a.pc a.power a.live
  have accRegion : accumulatorRegion t = localAcc s := by
    change (⟨t.sp, 32⟩ : Region) = ⟨(localAcc s).base, 32⟩
    rw [sp, local_acc_base]
  have copyRegion : inputCopyRegion t = localCopy s := by
    change (⟨t.sp + 32#64, 32⟩ : Region) = localCopy s
    rw [sp]
    rfl
  have expRegion : exponentRegion t = literalExponent s := congrArg (fun x => (⟨x, 32⟩ : Region)) exp
  have copiedApart : (localAcc s).Disjoint (localCopy s) :=
    subregions_disjoint a.stack (by change 64 ≤ 160; decide) (by decide)
  have areas : ProductAreas base t := by
    refine ⟨accRegion.symm ▸ a.acc_valid, copyRegion.symm ▸ a.copy_valid, a.pool, ?_, ?_⟩
    · rwa [accRegion, copyRegion]
    · rw [accRegion]; exact a.disjoint a.stackModulus 0 32 (by decide)
  have bytesValue := a.static_limbs (poolRegion base) a.pool a.stackModulus (by change 32 ≤ 40; decide)
  have invWord := a.static_word (poolRegion base) a.pool a.stackModulus 32 (by change 40 ≤ 40; decide)
  have acc : ReadBlock s.mem (localAcc s).base := a.local_read 0 (by decide)
  rw [local_acc_base] at acc
  have copy := a.local_read 32 (by decide)
  have write : WriteBlock s.mem (localAcc s).base := a.local_write 0 (by decide)
  rw [local_acc_base] at write
  have mod := read_block _ _ a.pool a.modulusRead (by change 32 ≤ 40; decide)
  have permitted (p : Word) (grant : s.mem.canWrite p 8 = true) : t.mem.canWrite p 8 = true :=
    (a.init_write_eq _ 8).trans grant
  refine ⟨path.keeps_code a.power, path.keeps_code a.multiply, init.2.2.1.trans a.live, areas,
    ⟨?_, ?_, ?_, ⟨a.init_read _ _ mod.first, a.init_read _ _ mod.second, a.init_read _ _ mod.third, a.init_read _ _ mod.fourth⟩,
      ?_, bytesValue.trans a.modulusMatch, invWord.trans a.inverseMatch, ?_, ?_⟩, a.exponent_ready, ?_, ?_⟩
  · rw [sp]; exact ⟨a.init_read _ _ acc.first, a.init_read _ _ acc.second, a.init_read _ _ acc.third, a.init_read _ _ acc.fourth⟩
  · rw [sp]; exact ⟨a.init_read _ _ copy.first, a.init_read _ _ copy.second, a.init_read _ _ copy.third, a.init_read _ _ copy.fourth⟩
  · rw [sp]; exact ⟨permitted _ write.first, permitted _ write.second, permitted _ write.third, permitted _ write.fourth⟩
  · exact a.init_read _ _ (caller_region_read _ _ a.pool a.modulusRead 32 8 (by change 40 ≤ 40; decide))
  · change (readLimbs (initialized s).mem (initialized s).sp).value < modulus
    rw [init.2.1, a.init_memory, written_limbs, one_words_value]
    exact Nat.mod_lt _ (by decide)
  · change copyValue (initialized s) < modulus
    rw [a.copied]
    exact a.canonical
  · rw [expRegion]; exact a.exponent
  · rw [accRegion, expRegion]; exact a.disjoint a.stackExponent 0 32 (by decide)

end PowerInputs

end Crypto.Kzg.FrInverse.ARM64
