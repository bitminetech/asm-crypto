import Proofs.Secp256k1ModPow.ARMGrants

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.P256.ModPow (encodeMont)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs ReadBlock WriteBlock)
open Crypto.Poly1305.ARM64 (run_append)

namespace Invocation

variable {base : Word} (c : Invocation base)

theorem original_base_after_save : (baseInput (opened c.cpu)).value = originalBase c.cpu := by
  have h := c.limbs_after_save c.baseValid c.stackBase 0 (by change 32 ≤ 32; exact Nat.le_refl _)
  change readLimbs (opened c.cpu).mem (c.cpu.readReg64 .x0 + 0#64) =
    readLimbs c.cpu.mem (c.cpu.readReg64 .x0 + 0#64) at h
  rw [BitVec.add_zero] at h
  simp only [baseInput, c.open_frame.base, h, originalBase]

theorem original_exp_after_save : exponentValue (opened c.cpu) = exponentInput c.cpu := by
  have h := c.limbs_after_save c.exponentValid c.stackExponent 0 (by change 32 ≤ 32; exact Nat.le_refl _)
  change readLimbs (opened c.cpu).mem (c.cpu.readReg64 .x1 + 0#64) = readLimbs c.cpu.mem (c.cpu.readReg64 .x1 + 0#64) at h
  rw [BitVec.add_zero] at h
  simp only [exponentValue, exponentInput, c.open_frame.exponent, h]

theorem original_table_after_save : tableValue (opened c.cpu) = modulusValue c.cpu := by
  have h := c.limbs_after_save c.tableValid c.stackTable 0 (by change 32 ≤ 104; decide)
  change readLimbs (opened c.cpu).mem (c.cpu.readReg64 .x2 + 0#64) = readLimbs c.cpu.mem (c.cpu.readReg64 .x2 + 0#64) at h
  rw [BitVec.add_zero] at h
  simp only [tableValue, modulusValue, c.open_frame.table, h]

theorem original_inverse_after_save : inverseValue (opened c.cpu) = inverseWord c.cpu := by
  have h := c.word_after_save c.tableValid c.stackTable 32 (by change 40 ≤ 104; decide)
  simp only [inverseValue, inverseWord, c.open_frame.table]
  exact congrArg BitVec.toNat h

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 12000 in
theorem open_operands : InitialOperands (opened c.cpu) := by
  let t := opened c.cpu
  have f : Opened c.cpu t := c.open_frame
  have g : Layout t.sp (t.readReg64 .x20) (t.readReg64 .x21) := c.open_layout
  have modulus : entireTable t = constants c.cpu := congrArg (fun p => (⟨p, 104⟩ : Region)) f.table
  have baseSrc : ReadBlock t.mem (t.readReg64 .x0) := by
    rw [f.base]
    have read := readable_block c.cpu.mem (leftInput c.cpu) 0 c.baseValid c.baseRead (by change 32 ≤ 32; exact Nat.le_refl _)
    apply c.readBlock_after_save
    simpa [leftInput] using read
  have oneSrc : ReadBlock t.mem (t.readReg64 .x21 + 40#64) := by
    rw [f.table]
    exact c.readBlock_after_save (readable_block c.cpu.mem (constants c.cpu) 40 c.tableValid c.tableRead (by change 72 ≤ 104; decide))
  have baseWrite : WriteBlock t.mem t.sp := by
    rw [f.stack]
    have hold := writable_block c.cpu.mem (stack c.cpu) 0 c.stackValid c.stackWrite (by change 32 ≤ 192; decide)
    apply c.writeBlock_after_save
    change WriteBlock c.cpu.mem (c.cpu.sp - 192#64 + 0#64) at hold
    rwa [BitVec.add_zero] at hold
  have accWrite : WriteBlock t.mem (t.sp + 32#64) := by
    rw [f.stack]
    exact c.writeBlock_after_save (writable_block c.cpu.mem (stack c.cpu) 32 c.stackValid c.stackWrite (by change 64 ≤ 192; decide))
  have poolSeparate : (baseRegion t.sp).Disjoint (entireTable t) := by
    rw [modulus]
    exact fun p both => c.stackTable p ⟨c.localBase_in both.1, both.2⟩
  have resources : CopyResources t := ⟨baseSrc, oneSrc, baseWrite, accWrite, g.baseValid, modulus.symm ▸ c.tableValid, poolSeparate⟩
  have afterSaveBase : ReadBlock t.mem t.sp := by
    rw [f.stack]
    have hold := readable_block c.cpu.mem (stack c.cpu) 0 c.stackValid c.stackRead (by change 32 ≤ 192; decide)
    apply c.readBlock_after_save
    change ReadBlock c.cpu.mem (c.cpu.sp - 192#64 + 0#64) at hold
    rwa [BitVec.add_zero] at hold
  refine ⟨resources, g, ?_, ?_, ?_, ?_, afterSaveBase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have exp : exponentRegion (t.readReg64 .x20) = publicInput c.cpu := congrArg exponentRegion f.exponent
    rw [exp]
    exact fun p both => c.stackExponent p ⟨c.localBase_in both.1, both.2⟩
  · rw [c.original_table_after_save, c.original_inverse_after_save]
    exact c.modulo
  · rw [c.original_base_after_save, c.original_table_after_save]
    exact c.baseReduced
  · simp only [oneInput, f.table, c.original_table_after_save]
    have h := c.limbs_after_save c.tableValid c.stackTable 40 (by change 72 ≤ 104; decide)
    change (readLimbs (opened c.cpu).mem ((opened c.cpu).readReg64 .x21 + 40#64)).value = _
    rw [c.open_frame.table]
    have numeric := congrArg Words.value h
    exact numeric.trans c.tableOne
  · rw [f.stack]
    exact c.readBlock_after_save (readable_block c.cpu.mem (stack c.cpu) 32 c.stackValid c.stackRead (by change 64 ≤ 192; decide))
  · rw [f.stack]
    exact c.readBlock_after_save (readable_block c.cpu.mem (stack c.cpu) 64 c.stackValid c.stackRead (by change 96 ≤ 192; decide))
  · rw [f.stack]
    exact c.writeBlock_after_save (writable_block c.cpu.mem (stack c.cpu) 64 c.stackValid c.stackWrite (by change 96 ≤ 192; decide))
  · rw [f.exponent]
    have read := readable_block c.cpu.mem (publicInput c.cpu) 0 c.exponentValid c.expRead (by change 32 ≤ 32; exact Nat.le_refl _)
    apply c.readBlock_after_save
    simpa [publicInput] using read
  · rw [f.table]
    have read := readable_block c.cpu.mem (constants c.cpu) 0 c.tableValid c.tableRead (by change 32 ≤ 104; decide)
    apply c.readBlock_after_save
    simpa [constants] using read
  · rw [f.table]
    exact c.read_after_save _ _ (caller_region_read _ _ c.tableValid c.tableRead 32 8 (by change 40 ≤ 104; decide))

end Invocation

end Crypto.Secp256k1.ModPow.ARM64
