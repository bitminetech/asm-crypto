import Proofs.BlsG2MulNegX.RISCVSailTransfer
import Proofs.BlsG2MulNegX.Memory

set_option autoImplicit false
set_option maxRecDepth 13000

namespace Crypto.BlsG2MulNegX.RISCV64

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

open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix InfinityModelLoaded)
open Crypto.BlsG2MulNegXImage
open EthLib.Cryptography.Bls (blsX)

abbrev Trace := List (List Access)
def point (s : CPU) := s.reg 10
def pos (s : CPU) := s.reg 11
def neg (s : CPU) := s.reg 12
def parameter (s : CPU) := s.pc + BitVec.ofInt 64 riscvParameterDelta
def inputPoint (s : CPU) := BlsG2Double.decode (BlsG2Double.readPoint s.mem (point s))
def stackRegion (s : CPU) : Region := ⟨s.reg 2-2864#64,2864⟩
def frame (s : CPU) : Region := ⟨s.reg 2-112#64,112⟩
def poolRegion (s : CPU) := BlsG2Mul.Standard.RISCV64.poolRegion (mulAnchor s)
def arithmeticPool (s : CPU) := BlsG2Mul.Standard.RISCV64.arithmeticPool (mulAnchor s)
def oneRegion (s : CPU) := BlsG2Mul.Standard.RISCV64.oneRegion (mulAnchor s)
def infinityRegion (s : CPU) := BlsG2Mul.Standard.RISCV64.infinityRegion (mulAnchor s)
def negPool (s : CPU) := BlsG2Neg.RISCV64.poolRegion (negBase s.pc)
def extent (s : CPU) (r : FullImage) : Region :=
  ⟨(linkedAt s).address r,byteLength ((linkedAt s).bytes r)+2⟩

inductive Input where
  | point | scalar | one | infinity | negModulus | pool
  | arithmetic (op : BlsFp2MulStandard.Operation)

inductive Output where
  | stack | pos | neg
  deriving DecidableEq

def source (s : CPU) : Input → Region
  | .point => pointRegion (point s)
  | .scalar => ⟨parameter s,32⟩
  | .one => oneRegion s
  | .infinity => infinityRegion s
  | .negModulus => negPool s
  | .pool => poolRegion s
  | .arithmetic op => arithmeticPool s op

def destination (s : CPU) : Output → Region
  | .stack => stackRegion s
  | .pos => pointRegion (pos s)
  | .neg => pointRegion (neg s)

def scopeAt (s : CPU) : BorrowScope where
  shared p := (∃ r, (extent s r).Contains p) ∨ ∃ i, (source s i).Contains p
  exclusive p := ∃ i, (destination s i).Contains p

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

structure Padding (entry curr : CPU) : Prop where
  main : Suffix curr.mem entry.pc riscvInstructions #[0x59,0x71]
  mul : BlsG2Mul.Standard.RISCV64.Padding (mulAnchor entry) curr

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  padding : Padding cpu cpu
  sourceValid : ∀ i, (source cpu i).Valid
  destValid : ∀ i, (destination cpu i).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  immutable : ∀ j i, (destination cpu j).Disjoint (source cpu i)
  disjoint : ∀ i j, i ≠ j → (destination cpu i).Disjoint (destination cpu j)
  separate : ∀ j r, (destination cpu j).Disjoint (extent cpu r)
  reads : ∀ i p, (source cpu i).Contains p → cpu.mem.canRead p 1 = true
  readDest : ∀ i p, (destination cpu i).Contains p → cpu.mem.canRead p 1 = true
  writes : ∀ i p, (destination cpu i).Contains p → cpu.mem.canWrite p 1 = true
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : (point cpu).toNat % 8 = 0
  posAligned : (pos cpu).toNat % 8 = 0
  negAligned : (neg cpu).toNat % 8 = 0
  parameterAligned : (parameter cpu).toNat % 8 = 0
  negBaseAligned : (negBase cpu.pc).toNat % 8 = 0
  infinityAligned : (infinityRegion cpu).base.toNat % 8 = 0
  oneAligned : (oneRegion cpu).base.toNat % 8 = 0
  negPoolAligned : (negPool cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion cpu).base.toNat % 8 = 0
  arithmeticAligned : ∀ op, (arithmeticPool cpu op).base.toNat % 8 = 0
  canonical : Canonical cpu.mem (point cpu)
  parameterMatches : (Crypto.P256.ModAdd.RISCV64.readLimbs cpu.mem (parameter cpu)).value = blsX
  negModulus : Crypto.BlsFpNeg.RISCV64.Standard.memoryWords cpu (negPool cpu).base = modulusWords
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  literal : InfinityModelLoaded cpu.mem (infinityRegion cpu).base
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384%modulus
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Addr) extends Resources base where
  permissions : ScopedPermissions (scopeAt cpu) cpu.mem

end Crypto.BlsG2MulNegX.RISCV64
