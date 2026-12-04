import Proofs.X25519.RISCV64PathFrame
import Proofs.X25519.RISCV64CallGrants
import Proofs.X25519.RISCV64Frame
import Proofs.X25519.Specification
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees RAMWindow)
open Crypto.Baseline
open Crypto.X25519.Invert.RISCV64 (TableLoaded tableBase)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def allocation (s : CPU) : Region := stackRegion (s.reg 2) 864
def scalarRegion (s : CPU) : Region := ⟨s.reg 10, 32⟩
def coordinateRegion (s : CPU) : Region := ⟨s.reg 11, 32⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 12, 32⟩
def tableRegion (base : Addr) : Region := ⟨tableBase (inverseBase base), 32⟩

def imageRegion (base : Addr) (image : Image) : Region :=
  ⟨image.address base, byteLength image.bytes + 2⟩

def scopeOf (base : Addr) (s : CPU) : BorrowScope where
  shared p :=
    (∃ image : Image, (imageRegion base image).Contains p) ∨ (tableRegion base).Contains p ∨
      (scalarRegion s).Contains p ∨ (coordinateRegion s).Contains p
  exclusive p := (allocation s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  baseAligned : base.toNat % 8 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  available : 864 ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  scalarValid : (scalarRegion cpu).Valid
  coordinateValid : (coordinateRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  scalarAligned : (cpu.reg 10).toNat % 8 = 0
  coordinateAligned : (cpu.reg 11).toNat % 8 = 0
  outputAligned : (cpu.reg 12).toNat % 8 = 0
  scalarApart : (allocation cpu).Disjoint (scalarRegion cpu)
  coordinateApart : (allocation cpu).Disjoint (coordinateRegion cpu)
  outputApart : (allocation cpu).Disjoint (outputRegion cpu)
  resultScalar : (outputRegion cpu).Disjoint (scalarRegion cpu)
  resultCoordinate : (outputRegion cpu).Disjoint (coordinateRegion cpu)
  stackRead : ∀ p, (allocation cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (allocation cpu).Contains p → cpu.mem.canWrite p 1 = true
  scalarRead : ∀ p, (scalarRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  coordinateRead : ∀ p, (coordinateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  images : NativeImages base cpu
  imageValid : ∀ img, (imageRegion base img).Valid
  table : TableLoaded (inverseBase base) cpu.mem
  tableValid : (tableRegion base).Valid
  permissions : ScopedPermissions (scopeOf base cpu) cpu.mem
  ram : ∀ p, (scopeOf base cpu).protected p → RAMWindow p 1

def scalarWords (s : CPU) : Words := readWords s.mem (s.reg 10)
def coordinateWords (s : CPU) : Words := readWords s.mem (s.reg 11)
def destinationWords (s out : CPU) : Words := readWords out.mem (s.reg 12)

def Invocation.publicInputs {base : Addr} (c : Invocation base) : PublicBoundary Unit where
  scalarAddress := c.cpu.reg 10
  coordinateAddress := c.cpu.reg 11
  resultAddress := c.cpu.reg 12
  stackPointer := c.cpu.reg 2
  codeBase := base
  returnAddress := c.cpu.reg 1
  profile := ()

def Invocation.publiclyAgrees {base : Addr} (a b : Invocation base) : Prop :=
  SamePublic a.publicInputs b.publicInputs (scalarWords a.cpu).bytes (coordinateWords a.cpu).bytes
    (scalarWords b.cpu).bytes (coordinateWords b.cpu).bytes

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scopeOf base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeOf base call.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu

theorem Invocation.allocationValid {base : Addr} (call : Invocation base) : (allocation call.cpu).Valid :=
  stackRegion_valid _ _ call.available

theorem Invocation.even {base : Addr} (call : Invocation base) : base.toNat % 2 = 0 := by
  have := call.baseAligned
  omega

theorem Invocation.scope_code {base : Addr} (c : Invocation base) (img : Image) (j : Nat)
    (hi : j < byteLength img.bytes + 2) :
    (scopeOf base c.cpu).protected (img.address base + BitVec.ofNat 64 j) :=
  Or.inl (Or.inl ⟨img, caller_region_contains_offset _ (c.imageValid img) j hi⟩)

end Crypto.X25519.Ladder.RISCV64
