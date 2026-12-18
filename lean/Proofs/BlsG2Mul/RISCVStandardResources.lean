import Proofs.BlsG2Mul.RISCVStandardChildren
import Proofs.BlsG2Mul.RISCVStandardInfinity

set_option autoImplicit false
set_option maxRecDepth 13000

namespace Crypto.BlsG2Mul.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Add.RISCV64 (ReadWindow WriteWindow)
open Crypto.RISCV64.Linked (Loaded)

def point (s : CPU) := s.reg 10
def scalarPtr (s : CPU) := s.reg 11
def output (s : CPU) := s.reg 12
def scalarRegion (s : CPU) : Region := ⟨scalarPtr s,32⟩
def stackRegion (s : CPU) : Region := ⟨s.reg 2-2752#64,2752⟩
def work (s : CPU) := s.reg 2-688#64
def childStack (s : CPU) := slice (stackRegion s) 0 2064
def saved (s : CPU) := slice (stackRegion s) 2640 112
def poolRegion (s : CPU) := BlsG2Add.RISCV64.poolRegion (addAnchor s)
def arithmeticPool (s : CPU) := BlsG2Add.RISCV64.arithmeticPool (addAnchor s)
def oneRegion (s : CPU) := BlsG2Add.RISCV64.oneRegion (addAnchor s)
def infinityRegion (s : CPU) : Region := ⟨s.pc+BitVec.ofInt 64 BlsG2MulProfileImage.riscvInfinityDelta,288⟩
def extent (s : CPU) (r : FullImage) : Region :=
  ⟨(linkedAt s).address r,byteLength ((linkedAt s).bytes r)+2⟩

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ r, (extent s r).Contains p) ∨ (∃ op, (arithmeticPool s op).Contains p) ∨
    (oneRegion s).Contains p ∨ (poolRegion s).Contains p ∨ (infinityRegion s).Contains p ∨
    (pointRegion (point s)).Contains p ∨ (scalarRegion s).Contains p
  exclusive p := (pointRegion (output s)).Contains p ∨ (stackRegion s).Contains p

structure Placed (entry curr : CPU) : Prop where
  loaded : Loaded (linkedAt entry) curr.mem
  exec : ∀ r, curr.mem.canExec (extent entry r).base (extent entry r).bytes = true
  even : ∀ r, (extent entry r).base.toNat % 2 = 0

theorem Placed.main_code {entry curr : CPU} (h : Placed entry curr) :
    Loaded (imagesAt entry) curr.mem := by
  constructor
  · rintro ⟨⟩
    exact h.loaded.bytes .main
  · rintro ⟨⟩
    exact h.loaded.readOnly .main

theorem Placed.grants {entry curr : CPU} (h : Placed entry curr) :
    Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt entry).bytes .main) entry.pc curr := by
  refine ⟨h.even .main, (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i hi
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (h.exec .main) i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2))

def Suffix (mem : Memory) (base : Addr) (code : List (Array UInt8)) (bytes : Array UInt8) : Prop :=
  ∀ i, (fits : i < bytes.size) → mem.read8 (base + BitVec.ofNat 64 (byteLength code + i)) = bytes[i].toBitVec

structure Padding (entry curr : CPU) : Prop where
  main : Suffix curr.mem entry.pc BlsG2MulProfileImage.riscvInstructions #[0x01,0x00]
  addition : Suffix curr.mem (addBase entry.pc) BlsG2Add.riscvInstructions BlsG2Add.riscvReturnFetchSuffix
  doubling : Suffix curr.mem (doubleBase entry.pc) BlsG2Double.riscvInstructions BlsG2Double.riscvReturnFetchSuffix

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  sourceValid : (pointRegion (point cpu)).Valid
  outputValid : (pointRegion (output cpu)).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : (poolRegion cpu).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  stackArithmetic : ∀ op, (stackRegion cpu).Disjoint (arithmeticPool cpu op)
  outArithmetic : ∀ op, (pointRegion (output cpu)).Disjoint (arithmeticPool cpu op)
  readArithmetic : ∀ op, ReadWindow (arithmeticPool cpu op) cpu.mem
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  stackSource : (stackRegion cpu).Disjoint (pointRegion (point cpu))
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (output cpu))
  stackPool : (stackRegion cpu).Disjoint (poolRegion cpu)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : (pointRegion (output cpu)).Disjoint (poolRegion cpu)
  outCode : ∀ r, (pointRegion (output cpu)).Disjoint (extent cpu r)
  disjoint : (pointRegion (output cpu)).Disjoint (pointRegion (point cpu))
  readSource : ReadWindow (pointRegion (point cpu)) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ReadWindow (poolRegion cpu) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (output cpu)) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : (point cpu).toNat % 8 = 0
  outputAligned : (output cpu).toNat % 8 = 0
  canonical : Canonical cpu.mem (point cpu)
  padding : Padding cpu cpu
  readOutput : ReadWindow (pointRegion (output cpu)) cpu.mem
  scalarValid : (scalarRegion cpu).Valid
  stackScalar : (stackRegion cpu).Disjoint (scalarRegion cpu)
  outScalar : (pointRegion (output cpu)).Disjoint (scalarRegion cpu)
  scalarAligned : (scalarPtr cpu).toNat % 8 = 0
  readScalar : ReadWindow (scalarRegion cpu) cpu.mem
  infinityValid : (infinityRegion cpu).Valid
  readInfinity : ReadWindow (infinityRegion cpu) cpu.mem
  stackInfinity : (stackRegion cpu).Disjoint (infinityRegion cpu)
  outInfinity : (pointRegion (output cpu)).Disjoint (infinityRegion cpu)
  infinityAligned : (infinityRegion cpu).base.toNat % 8 = 0
  literal : InfinityModelLoaded cpu.mem (infinityRegion cpu).base
  oneValid : (oneRegion cpu).Valid
  readOne : ReadWindow (oneRegion cpu) cpu.mem
  stackOne : (stackRegion cpu).Disjoint (oneRegion cpu)
  outOne : (pointRegion (output cpu)).Disjoint (oneRegion cpu)
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384%modulus
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Addr) extends Resources base where
  permissions : ScopedPermissions (scopeAt cpu) cpu.mem

end Crypto.BlsG2Mul.Standard.RISCV64
