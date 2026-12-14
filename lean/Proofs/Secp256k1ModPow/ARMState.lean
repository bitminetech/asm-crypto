import Proofs.Secp256k1ModPow.ARMProducts
import Proofs.Secp256k1ModPow.ARMMemory

namespace Crypto.Secp256k1.ModPow.ARM64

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
def squareRegion (stack : Word) : Region := ⟨stack + 64#64, 32⟩
def exponentRegion (ptr : Word) : Region := ⟨ptr, 32⟩
def tableRegion (ptr : Word) : Region := ⟨ptr, 40⟩

structure Layout (stack exp table : Word) : Prop where
  squareValid : (squareRegion stack).Valid
  squareBase : (squareRegion stack).Disjoint (baseRegion stack)
  squareAcc : (squareRegion stack).Disjoint (accRegion stack)
  squareExp : (squareRegion stack).Disjoint (exponentRegion exp)
  squareTable : (squareRegion stack).Disjoint (tableRegion table)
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
  squareReads : ReadBlock s.mem (s.sp + 64#64)
  squareWrites : WriteBlock s.mem (s.sp + 64#64)
  accWrites : WriteBlock s.mem (s.sp + 32#64)
  modulo : Modulus (tableValue s) (inverseValue s)
  baseBound : baseValue s < tableValue s
  accBound : accValue s < tableValue s

theorem ProductSite.operands (site : ProductSite) (s : Arm64.State) (ready : Ready s) : Operands (Crypto.Ed25519.ScalarMul.ARM64.reordered (site.callee s)) := by
  rcases site.enter s with ⟨_, dst, left, right, table, mem, _, _⟩
  obtain ⟨d, l, r, m, memory, _⟩ := Crypto.Ed25519.ScalarMul.ARM64.reorder_effect (site.callee s)
  constructor
  · rw [memory, l, mem, left]
    cases site
    · exact ready.accReads
    · exact ready.squareReads
  · rw [memory, r, mem, right]; cases site <;> simpa [ProductSite.rightOffset] using (by first | exact ready.accReads | exact ready.baseReads)
  · rw [memory, m, mem, table]; exact ready.tableReads
  · rw [memory, m, mem, table]; exact ready.inverseRead
  · unfold inverse
    rw [memory, m, mem, table]; exact ready.modulo
  · rw [memory, d, mem, dst]
    cases site
    · exact ready.squareWrites
    · exact ready.accWrites
  · rw [memory, r, m, mem, right, table]; cases site <;> simpa [ProductSite.rightOffset] using (by first | exact ready.accBound | exact ready.baseBound)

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
  memory : ∀ p, ¬ (accRegion s.sp).Contains p → ¬ (squareRegion s.sp).Contains p → out.mem.cells p = s.mem.cells p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem transfer_update (s out : Arm64.State) (before : Ready s) (w : Words)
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
  · intro p away _
    rw [write]
    exact cells_preserved s.mem (accRegion s.sp) w p dstSize geo.accValid away

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem square_update (s out : Arm64.State) (before : Ready s) (w : Words)
    (registers : Registers s out) (write : out.mem = writeLimbs s.mem (s.sp + 64#64) w) : Updated s out := by
  let geo := before.layout
  have dstSize : 32 ≤ (squareRegion s.sp).bytes := by change 32 ≤ 32; exact Nat.le_refl _
  have baseSize : 0 + 32 ≤ (baseRegion s.sp).bytes := by change 32 ≤ 32; exact Nat.le_refl _
  have expSize : 0 + 32 ≤ (exponentRegion (s.readReg64 .x20)).bytes := by change 32 ≤ 32; exact Nat.le_refl _
  have tableSize : 0 + 32 ≤ (tableRegion (s.readReg64 .x21)).bytes := by change 32 ≤ 40; decide
  have tailSize : 32 + 8 ≤ (tableRegion (s.readReg64 .x21)).bytes := by change 40 ≤ 40; exact Nat.le_refl _
  have priorBase := limbs_preserved s.mem (squareRegion s.sp) (baseRegion s.sp) w 0 dstSize baseSize
    geo.squareValid geo.baseValid geo.squareBase
  have priorExp := limbs_preserved s.mem (squareRegion s.sp) (exponentRegion (s.readReg64 .x20)) w 0 dstSize expSize
    geo.squareValid geo.expValid geo.squareExp
  have priorTable := limbs_preserved s.mem (squareRegion s.sp) (tableRegion (s.readReg64 .x21)) w 0 dstSize tableSize
    geo.squareValid geo.tableValid geo.squareTable
  have priorInverse := Crypto.BlsFp2Add.word_read_after_disjoint_writes s.mem (squareRegion s.sp)
    (tableRegion (s.readReg64 .x21)) (wordAt w) 4 dstSize geo.squareValid geo.tableValid geo.squareTable 32 tailSize
  constructor
  · show (readLimbs out.mem out.sp).value = _
    rw [write, registers.stack]; simpa [squareRegion, baseRegion] using congrArg Words.value priorBase
  · show (readLimbs out.mem (out.readReg64 .x20)).value = _
    rw [write, registers.exponent]; simpa [squareRegion, exponentRegion] using congrArg Words.value priorExp
  · show (readLimbs out.mem (out.readReg64 .x21)).value = _
    rw [write, registers.table]; simpa [squareRegion, tableRegion] using congrArg Words.value priorTable
  · show (out.mem.read64 (out.readReg64 .x21 + 32#64)).toNat = _
    rw [write, registers.table]; exact congrArg BitVec.toNat priorInverse
  · intro p _ away
    rw [write]
    exact cells_preserved s.mem (squareRegion s.sp) w p dstSize geo.squareValid away

theorem updated_ready (s out : Arm64.State) (initial : Ready s) (w : Words) (registers : Registers s out)
    (write : out.mem = writeLimbs s.mem (s.sp + 32#64) w) (same : Updated s out) (reduced : w.value < tableValue s) : Ready out := by
  constructor
  · rw [registers.stack, registers.exponent, registers.table]; exact initial.layout
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.baseReads
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.accReads
  · rw [write, registers.table]; exact assigned_reads _ _ _ _ initial.tableReads
  · rw [write, registers.exponent]; exact assigned_reads _ _ _ _ initial.expReads
  · rw [write, registers.table]; exact writeWords_canRead _ _ _ _ _ _ initial.inverseRead
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.squareReads
  · rw [write, registers.stack]; exact assigned_writes _ _ _ _ initial.squareWrites
  · rw [write, registers.stack]; exact assigned_writes _ _ _ _ initial.accWrites
  · rw [same.table, same.inverse]; exact initial.modulo
  · rw [same.base, same.table]; exact initial.baseBound
  · change (readLimbs out.mem (out.sp + 32#64)).value < tableValue out
    rw [write, registers.stack, limbs_written, same.table]; exact reduced

theorem square_ready (s out : Arm64.State) (initial : Ready s) (w : Words) (registers : Registers s out)
    (write : out.mem = writeLimbs s.mem (s.sp + 64#64) w) (same : Updated s out) : Ready out := by
  constructor
  · rw [registers.stack, registers.exponent, registers.table]; exact initial.layout
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.baseReads
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.accReads
  · rw [write, registers.table]; exact assigned_reads _ _ _ _ initial.tableReads
  · rw [write, registers.exponent]; exact assigned_reads _ _ _ _ initial.expReads
  · rw [write, registers.table]; exact writeWords_canRead _ _ _ _ _ _ initial.inverseRead
  · rw [write, registers.stack]; exact assigned_reads _ _ _ _ initial.squareReads
  · rw [write, registers.stack]; exact assigned_writes _ _ _ _ initial.squareWrites
  · rw [write, registers.stack]; exact assigned_writes _ _ _ _ initial.accWrites
  · rw [same.table, same.inverse]; exact initial.modulo
  · rw [same.base, same.table]; exact initial.baseBound
  · change (readLimbs out.mem (out.sp + 32#64)).value < tableValue out
    rw [write, registers.stack, same.table]
    have keep := limbs_preserved s.mem (squareRegion s.sp) (accRegion s.sp) w 0
      (by change 32 ≤ 32; decide) (by change 32 ≤ 32; decide) initial.layout.squareValid initial.layout.accValid initial.layout.squareAcc
    simp only [accRegion, squareRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at keep
    rw [keep]
    exact initial.accBound

structure ProductResult (site : ProductSite) (s out : Arm64.State) : Prop where
  ready : Ready out
  regs : Registers s out
  stable : Updated s out
  pc : out.pc = s.pc + (if site.rightOffset = 32 then 44#64 else 20#64)
  value : accValue out = Crypto.P256.ModMul.referenceValue (tableValue s) (accValue s)
    (readLimbs s.mem (s.sp + site.rightOffset.zeroExtend 64)).value

end Crypto.Secp256k1.ModPow.ARM64
