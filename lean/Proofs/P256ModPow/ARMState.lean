import Proofs.P256ModPow.ARMProducts
import Proofs.P256ModPow.ARMMemory

namespace Crypto.P256.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.ARM64 (Operands inverse)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs wordAt writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

abbrev Word := BitVec 64

def baseRegion (stack : Word) : Region := ⟨stack, 32⟩
def accRegion (stack : Word) : Region := ⟨stack + 32#64, 32⟩
def exponentRegion (ptr : Word) : Region := ⟨ptr, 32⟩
def tableRegion (ptr : Word) : Region := ⟨ptr, 40⟩

structure Layout (stack exp table : Word) : Prop where
  baseValid : (baseRegion stack).Valid
  accValid : (accRegion stack).Valid
  expValid : (exponentRegion exp).Valid
  tableValid : (tableRegion table).Valid
  baseSeparate : (accRegion stack).Disjoint (baseRegion stack)
  expSeparate : (accRegion stack).Disjoint (exponentRegion exp)
  tableSeparate : (accRegion stack).Disjoint (tableRegion table)

abbrev baseValue (s : Arm64.State) : Nat := (readLimbs s.mem s.sp).value
abbrev accValue (s : Arm64.State) : Nat := (readLimbs s.mem (s.sp + 32#64)).value
abbrev exponentValue (s : Arm64.State) : Nat := (readLimbs s.mem (s.readReg64 .x20)).value
abbrev tableValue (s : Arm64.State) : Nat := (readLimbs s.mem (s.readReg64 .x21)).value
abbrev inverseValue (s : Arm64.State) : Nat := (s.mem.read64 (s.readReg64 .x21 + 32#64)).toNat

structure Ready (s : Arm64.State) : Prop where
  layout : Layout s.sp (s.readReg64 .x20) (s.readReg64 .x21)
  baseReads : ReadBlock s.mem s.sp
  accReads : ReadBlock s.mem (s.sp + 32#64)
  tableReads : ReadBlock s.mem (s.readReg64 .x21)
  expReads : ReadBlock s.mem (s.readReg64 .x20)
  inverseRead : s.mem.canRead (s.readReg64 .x21 + 32#64) 8 = true
  accWrites : WriteBlock s.mem (s.sp + 32#64)
  modulo : Modulus (tableValue s) (inverseValue s)
  baseBound : baseValue s < tableValue s
  accBound : accValue s < tableValue s

theorem ProductSite.operands (site : ProductSite) (s : Arm64.State) (ready : Ready s) : Operands (site.callee s) := by
  rcases site.enter s with ⟨_, dst, left, right, table, mem, _, _⟩
  constructor
  · rw [mem, left]; exact ready.accReads
  · rw [mem, right]; cases site <;> simpa [ProductSite.rightOffset] using (by first | exact ready.accReads | exact ready.baseReads)
  · rw [mem, table]; exact ready.tableReads
  · rw [mem, table]; exact ready.inverseRead
  · unfold inverse
    rw [mem, table]; exact ready.modulo
  · rw [mem, dst]; exact ready.accWrites
  · rw [mem, left, table]; exact ready.accBound
  · rw [mem, right, table]; cases site <;> simpa [ProductSite.rightOffset] using (by first | exact ready.accBound | exact ready.baseBound)

structure Registers (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp
  status : out.status = s.status
  result : out.readReg64 .x19 = s.readReg64 .x19
  exponent : out.readReg64 .x20 = s.readReg64 .x20
  table : out.readReg64 .x21 = s.readReg64 .x21
  counter : out.readReg64 .x22 = s.readReg64 .x22

structure Updated (s out : Arm64.State) : Prop where
  base : baseValue out = baseValue s
  exponent : exponentValue out = exponentValue s
  table : tableValue out = tableValue s
  inverse : inverseValue out = inverseValue s
  memory : ∀ p, ¬ (accRegion s.sp).Contains p → out.mem.cells p = s.mem.cells p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem transfer_update (s out : Arm64.State) (before : Ready s) (w : Words)
    (registers : Registers s out) (write : out.mem = writeLimbs s.mem (s.sp + 32#64) w) : Updated s out := by
  let geo := before.layout
  have dstSize : 32 ≤ (accRegion s.sp).bytes := by change 32 ≤ 32; exact Nat.le_refl _
  have baseSize : 0 + 32 ≤ (baseRegion s.sp).bytes := by change 32 ≤ 32; exact Nat.le_refl _
  have expSize : 0 + 32 ≤ (exponentRegion (s.readReg64 .x20)).bytes := by change 32 ≤ 32; exact Nat.le_refl _
  have tableSize : 0 + 32 ≤ (tableRegion (s.readReg64 .x21)).bytes := by change 32 ≤ 40; decide
  have tailSize : 32 + 8 ≤ (tableRegion (s.readReg64 .x21)).bytes := by change 40 ≤ 40; exact Nat.le_refl _
  have priorBase := limbs_preserved s.mem (accRegion s.sp) (baseRegion s.sp) w 0 dstSize baseSize
    geo.accValid geo.baseValid geo.baseSeparate
  have priorExp := limbs_preserved s.mem (accRegion s.sp) (exponentRegion (s.readReg64 .x20)) w 0 dstSize expSize
    geo.accValid geo.expValid geo.expSeparate
  have priorTable := limbs_preserved s.mem (accRegion s.sp) (tableRegion (s.readReg64 .x21)) w 0 dstSize tableSize
    geo.accValid geo.tableValid geo.tableSeparate
  have priorInverse := Crypto.BlsFp2Add.word_read_after_disjoint_writes s.mem (accRegion s.sp)
    (tableRegion (s.readReg64 .x21)) (wordAt w) 4 dstSize geo.accValid geo.tableValid geo.tableSeparate 32 tailSize
  constructor
  · show (readLimbs out.mem out.sp).value = _
    rw [write, registers.stack]; simpa [accRegion, baseRegion] using congrArg Words.value priorBase
  · show (readLimbs out.mem (out.readReg64 .x20)).value = _
    rw [write, registers.exponent]; simpa [accRegion, exponentRegion] using congrArg Words.value priorExp
  · show (readLimbs out.mem (out.readReg64 .x21)).value = _
    rw [write, registers.table]; simpa [accRegion, tableRegion] using congrArg Words.value priorTable
  · show (out.mem.read64 (out.readReg64 .x21 + 32#64)).toNat = _
    rw [write, registers.table]; exact congrArg BitVec.toNat priorInverse
  · intro p away
    rw [write]
    exact cells_preserved s.mem (accRegion s.sp) w p dstSize geo.accValid away

private theorem updated_ready (s out : Arm64.State) (initial : Ready s) (w : Words) (registers : Registers s out)
    (write : out.mem = writeLimbs s.mem (s.sp + 32#64) w) (same : Updated s out) (reduced : w.value < tableValue s) : Ready out := by
  constructor
  · rw [registers.stack, registers.exponent, registers.table]; exact initial.layout
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.baseReads
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.accReads
  · rw [write, registers.table]; exact assigned_reads _ _ _ _ initial.tableReads
  · rw [write, registers.exponent]; exact assigned_reads _ _ _ _ initial.expReads
  · rw [write, registers.table]; exact writeWords_canRead _ _ _ _ _ _ initial.inverseRead
  · rw [write, registers.stack]; exact assigned_writes _ _ _ _ initial.accWrites
  · rw [same.table, same.inverse]; exact initial.modulo
  · rw [same.base, same.table]; exact initial.baseBound
  · change (readLimbs out.mem (out.sp + 32#64)).value < tableValue out
    rw [write, registers.stack, limbs_written, same.table]; exact reduced

structure ProductResult (site : ProductSite) (s out : Arm64.State) : Prop where
  ready : Ready out
  regs : Registers s out
  stable : Updated s out
  pc : out.pc = s.pc + 20#64
  value : accValue out = Crypto.P256.ModMul.referenceValue (tableValue s) (accValue s)
    (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem ProductSite.product_effect (site : ProductSite) (s : Arm64.State) (initial : Ready s) :
    ProductResult site s (site.result s) := by
  rcases site.serial_product s (site.operands s initial) with ⟨w, memory, value, pc, status, stack, regs⟩
  have kept : Registers s (site.result s) :=
    ⟨stack, status, regs ⟨0, by decide⟩, regs ⟨1, by decide⟩, regs ⟨2, by decide⟩, regs ⟨3, by decide⟩⟩
  have stable := transfer_update s (site.result s) initial w kept memory
  have reduced : w.value < tableValue s := by
    rw [value, Crypto.P256.ModMul.referenceValue]
    have pos := initial.modulo.positive
    have positive : 0 < (tableValue s : Int) := by exact_mod_cast pos
    let product := (accValue s : Int) * (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value *
      Crypto.P256.ModMul.radix.gcdA (tableValue s)
    exact (Int.toNat_lt (Int.emod_nonneg product positive.ne')).mpr (Int.emod_lt_of_pos product positive)
  refine ⟨updated_ready s (site.result s) initial w kept memory stable reduced, kept, stable, pc, ?_⟩
  change (readLimbs (site.result s).mem ((site.result s).sp + 32#64)).value = _
  rw [memory, stack, limbs_written, value]

end Crypto.P256.ModPow.ARM64
