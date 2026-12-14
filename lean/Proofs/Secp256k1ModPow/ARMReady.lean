import Proofs.Secp256k1ModPow.ARMCopies

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs wordAt writeLimbs)
open Crypto.P256.ModMul (Modulus)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

structure InitialOperands (s : Arm64.State) extends CopyResources s where
  layout : Layout s.sp (s.readReg64 .x20) (s.readReg64 .x21)
  baseSeparateExponent : (baseRegion s.sp).Disjoint (exponentRegion (s.readReg64 .x20))
  modulo : Modulus (tableValue s) (inverseValue s)
  reduced : (baseInput s).value < tableValue s
  oneValue : (oneInput s).value = encodeMont (tableValue s) 1
  baseSlot : ReadBlock s.mem s.sp
  accSlot : ReadBlock s.mem (s.sp + 32#64)
  squareSlot : ReadBlock s.mem (s.sp + 64#64)
  squareWrite : WriteBlock s.mem (s.sp + 64#64)
  exponentReads : ReadBlock s.mem (s.readReg64 .x20)
  modulusReads : ReadBlock s.mem (s.readReg64 .x21)
  inverseRead : s.mem.canRead (s.readReg64 .x21 + 32#64) 8 = true

structure InitResult (s t : Arm64.State) : Prop where
  initialized : Initialized s t
  ready : Ready t
  base : baseValue t = (baseInput s).value
  exponent : exponentValue t = exponentValue s
  table : tableValue t = tableValue s
  inverse : inverseValue t = inverseValue s
  accumulator : accValue t = encodeMont (tableValue s) 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
theorem initial_ready (s : Arm64.State) (inputs : InitialOperands s) : InitResult s (initializeState s) := by
  let t := initializeState s
  let g := inputs.layout
  have h : Initialized s t := initialize_effect s inputs.toCopyResources
  have bases : readLimbs (initialMemory s) s.sp = baseInput s := by
    have kept := limbs_preserved (baseMemory s) (accRegion s.sp) (baseRegion s.sp) (oneInput s) 0
      (by change 32 ≤ 32; exact Nat.le_refl _) (by change 32 ≤ 32; exact Nat.le_refl _) g.accValid g.baseValid g.baseSeparate
    change readLimbs (initialMemory s) (s.sp + 0#64) = readLimbs (baseMemory s) (s.sp + 0#64) at kept
    rw [BitVec.add_zero] at kept
    exact kept.trans (limbs_written _ _ _)
  have exponentReads : readLimbs (initialMemory s) (s.readReg64 .x20) = readLimbs s.mem (s.readReg64 .x20) := by
    have keep₀ := limbs_preserved s.mem (baseRegion s.sp) (exponentRegion (s.readReg64 .x20)) (baseInput s) 0
      (by change 32 ≤ 32; exact Nat.le_refl _) (by change 32 ≤ 32; exact Nat.le_refl _) g.baseValid g.expValid inputs.baseSeparateExponent
    have keep₁ := limbs_preserved (baseMemory s) (accRegion s.sp) (exponentRegion (s.readReg64 .x20)) (oneInput s) 0
      (by change 32 ≤ 32; exact Nat.le_refl _) (by change 32 ≤ 32; exact Nat.le_refl _) g.accValid g.expValid g.expSeparate
    simpa [exponentRegion] using keep₁.trans keep₀
  have modulusReads : readLimbs (initialMemory s) (s.readReg64 .x21) = readLimbs s.mem (s.readReg64 .x21) := by
    have keep₀ := limbs_preserved s.mem (baseRegion s.sp) (entireTable s) (baseInput s) 0
      (by change 32 ≤ 32; exact Nat.le_refl _) (by change 32 ≤ 104; decide) g.baseValid inputs.entireValid inputs.baseTable
    have keep₁ := limbs_preserved (baseMemory s) (accRegion s.sp) (tableRegion (s.readReg64 .x21)) (oneInput s) 0
      (by change 32 ≤ 32; exact Nat.le_refl _) (by change 32 ≤ 40; decide) g.accValid g.tableValid g.tableSeparate
    simpa [entireTable, tableRegion] using keep₁.trans keep₀
  have inverseRead : (initialMemory s).read64 (s.readReg64 .x21 + 32#64) = s.mem.read64 (s.readReg64 .x21 + 32#64) := by
    have keep₀ := Crypto.BlsFp2Add.word_read_after_disjoint_writes s.mem (baseRegion s.sp) (entireTable s) (wordAt (baseInput s)) 4
      (by change 32 ≤ 32; exact Nat.le_refl _) g.baseValid inputs.entireValid inputs.baseTable 32 (by change 40 ≤ 104; decide)
    have keep₁ := Crypto.BlsFp2Add.word_read_after_disjoint_writes (baseMemory s) (accRegion s.sp) (tableRegion (s.readReg64 .x21))
      (wordAt (oneInput s)) 4 (by change 32 ≤ 32; exact Nat.le_refl _) g.accValid g.tableValid g.tableSeparate 32
      (by change 40 ≤ 40; exact Nat.le_refl _)
    exact keep₁.trans keep₀
  have base : baseValue t = (baseInput s).value := by
    simp only [baseValue, h.memory, h.stack, bases]
  have exp : exponentValue t = exponentValue s := by
    simp only [exponentValue, h.memory, h.exponent, exponentReads]
  have modulus : tableValue t = tableValue s := by
    simp only [tableValue, h.memory, h.table, modulusReads]
  have inv : inverseValue t = inverseValue s := by
    simp only [inverseValue, h.memory, h.table, inverseRead]
  have accumulator : accValue t = encodeMont (tableValue s) 1 := by
    simp only [accValue, h.memory, h.stack, initialMemory, limbs_written, inputs.oneValue]
  refine ⟨h, ?_, base, exp, modulus, inv, accumulator⟩
  have reads (p : Word) (r : ReadBlock s.mem p) : ReadBlock (initialMemory s) p :=
    assigned_reads _ _ _ _ (assigned_reads _ _ _ _ r)
  have invPermission : (initialMemory s).canRead (s.readReg64 .x21 + 32#64) 8 = true :=
    writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ inputs.inverseRead)
  constructor
  · rw [h.stack, h.exponent, h.table]; exact inputs.layout
  · rw [h.memory, h.stack]; exact reads _ inputs.baseSlot
  · rw [h.memory, h.stack]; exact reads _ inputs.accSlot
  · rw [h.memory, h.table]; exact reads _ inputs.modulusReads
  · rw [h.memory, h.exponent]; exact reads _ inputs.exponentReads
  · rw [h.memory, h.table]; exact invPermission
  · rw [h.memory, h.stack]; exact reads _ inputs.squareSlot
  · rw [h.memory, h.stack]; exact assigned_writes _ _ _ _ (assigned_writes _ _ _ _ inputs.squareWrite)
  · rw [h.memory, h.stack]; exact assigned_writes _ _ _ _ (assigned_writes _ _ _ _ inputs.initialWrites)
  · rw [modulus, inv]; exact inputs.modulo
  · rw [base, modulus]; exact inputs.reduced
  · rw [accumulator, modulus]; exact Nat.mod_lt _ inputs.modulo.positive

end Crypto.Secp256k1.ModPow.ARM64
