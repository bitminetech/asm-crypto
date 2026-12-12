import Proofs.KzgRootsOfUnity.Qualified.RISCVPrelude
import Proofs.KzgRootsOfUnity.Qualified.RISCVSailLinked
import Proofs.KzgFrFromU64.RISCVInvocation
import Proofs.KzgFrPow.RISCVInvocation
import Proofs.KzgRootsOfUnity.Output

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region BorrowScope EnvironmentAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrPow (limb)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64.SailPort

def stackArea (s : CPU) := stackRegion (s.reg 2#5) 480
def tableArea (s : CPU) (order : Nat) := outputRegion (s.reg 11#5) order
def codeArea (base : Addr) (r : Routine) : Region := ⟨r.address base, byteLength r.bytes + 2⟩
def exponentPool (base : Addr) : Region := ⟨exponentAddress base, 32⟩
def rootOnePool (base : Addr) : Region := ⟨oneAddress base, 32⟩
def multiplyPool (base : Addr) : Region :=
  ⟨multiplyBase base + BitVec.ofNat 64 Crypto.Kzg.FrMul.riscvModulusOffset, 40⟩
def powerOnePool (base : Addr) : Region := Crypto.Kzg.FrPow.RISCV64.linkedOne (powerBase base)
def generatorRadix (base : Addr) : Region := Crypto.Kzg.FrFromU64.RISCV64.radixRegion (fromU64Base base)

def orderArea (s : CPU) : Region := ⟨s.reg 10#5, 8⟩

def constants (base : Addr) (s : CPU) : List Region :=
  [exponentPool base, rootOnePool base, multiplyPool base, powerOnePool base, generatorRadix base, orderArea s]

def scope (base : Addr) (s : CPU) (order : Nat) : BorrowScope where
  shared p := (∃ r, (codeArea base r).Contains p) ∨ ∃ region ∈ constants base s, region.Contains p
  exclusive p := (stackArea s).Contains p ∨ (tableArea s order).Contains p

structure Invocation (base : Addr) (s : CPU) (order : Nat) : Prop where
  pc : s.pc = base
  validOrder : ValidOrder order
  input : s.mem.read64 (s.reg 10#5) = BitVec.ofNat 64 order
  inputAlign : (s.reg 10#5).toNat % 8 = 0
  code : LinkedCodeLoaded base s.mem
  codeValid : ∀ r, (codeArea base r).Valid
  exec : ∀ r, s.mem.canExec (codeArea base r).base (codeArea base r).bytes = true
  codeAligned : base.toNat % 8 = 0
  stackSize : 480 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  returnAlign : (s.reg 1#5).toNat % 2 = 0
  tableAlign : (s.reg 11#5).toNat % 8 = 0
  tableValid : (tableArea s order).Valid
  poolValid : ∀ r ∈ constants base s, r.Valid
  stackCode : ∀ r, (stackArea s).Disjoint (codeArea base r)
  tableCode : ∀ r, (tableArea s order).Disjoint (codeArea base r)
  stackPool : ∀ r ∈ constants base s, (stackArea s).Disjoint r
  tablePool : ∀ r ∈ constants base s, (tableArea s order).Disjoint r
  stackTable : (stackArea s).Disjoint (tableArea s order)
  stackRead : ∀ p, (stackArea s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackArea s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (tableArea s order).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (tableArea s order).Contains p → s.mem.canWrite p 1 = true
  poolRead : ∀ r ∈ constants base s, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) = limb modulusMinusOne i
  tableOne : readLimbs s.mem (oneAddress base) = oneWords
  powerOne : readLimbs s.mem (powerOnePool base).base = oneWords
  radix : (readLimbs s.mem (generatorRadix base).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulus : readLimbs s.mem (multiplyPool base).base = modulusWords
  inverse : s.mem.read64 ((multiplyPool base).base + 32#64) = BitVec.ofNat 64 negInverse

structure ScopedInvocation (base : Addr) (s : CPU) (order : Nat) : Prop extends Invocation base s order where
  permissions : ScopedPermissions (scope base s order) s.mem

theorem Invocation.stack_valid {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    (stackArea s).Valid := stackRegion_valid _ _ c.stackSize

theorem Invocation.code_held {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    ∀ p, codeBytes base p → (scope base s order).protected p := by
  rintro p ⟨r, j, inside, rfl⟩
  exact .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeValid r) j inside⟩)

theorem Invocation.root_fetch {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    Crypto.Poly1305.RISCV64.CodeGrants Routine.roots.bytes (Routine.roots.address base) s := by
  refine ⟨?_, ?_⟩
  · change base.toNat % 2 = 0
    have := c.codeAligned
    omega
  · apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j within
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (c.exec .roots) j
      (by change j < byteLength Routine.roots.bytes + 2; omega)

structure Environment (base : Addr) (s : CPU) (order : Nat) where
  schedule : Crypto.RISCV64.MemorySchedule (scope base s order).protected
  event : Nat → CPU → Crypto.Baseline.AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base s order) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) s.mem
  ram : ∀ p, (scope base s order).protected p → RAMWindow p 1

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
