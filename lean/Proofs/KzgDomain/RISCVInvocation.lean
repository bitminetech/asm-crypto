import Proofs.KzgDomain.RISCVWrapper
import Proofs.KzgDomain.RISCVRetire
import Proofs.KzgRootsOfUnity.RISCVEqual
import Proofs.KzgBitReversal.RISCV64Equal

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.Baseline (Region BorrowScope AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.RISCV64 (Routine)
open Crypto.RISCV64.SailPort

def frame (s : CPU) := stackRegion (s.reg 2#5) 544
def table (s : CPU) := Crypto.Kzg.RootsOfUnity.outputRegion (s.reg 10#5) 4096
def saves (s : CPU) := regionSlice (frame s) 432 112
def codeRegion (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def reversalRegion (base : Addr) : Region :=
  ⟨reversalBase base, byteLength Crypto.KzgBitReversal.riscvInstructions + 2⟩

def fixedRegion (base : Addr) (p : Addr) : Prop :=
  (codeRegion base).Contains p ∨ (reversalRegion base).Contains p ∨
    (∃ tag, (Crypto.Kzg.RootsOfUnity.RISCV64.codeArea (rootsBase base) tag).Contains p) ∨
    (∃ area ∈ Crypto.Kzg.RootsOfUnity.RISCV64.constants (rootsBase base), area.Contains p)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared := fixedRegion base
  exclusive p := (frame s).Contains p ∨ (table s).Contains p

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  wrapperAlign : base.toNat % 2 = 0
  enoughStack : 544 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  returnAlign : (s.reg 1#5).toNat % 2 = 0
  tableAlign : (s.reg 10#5).toNat % 8 = 0
  rootsAlign : (rootsBase base).toNat % 8 = 0
  tableValid : (table s).Valid
  codeValid : (codeRegion base).Valid
  reversalValid : (reversalRegion base).Valid
  rootCodeValid : ∀ r : Routine, (Crypto.Kzg.RootsOfUnity.RISCV64.codeArea (rootsBase base) r).Valid
  poolValid : ∀ r ∈ Crypto.Kzg.RootsOfUnity.RISCV64.constants (rootsBase base), r.Valid
  stackTable : (frame s).Disjoint (table s)
  stackFixed : ∀ p, (frame s).Contains p → ¬fixedRegion base p
  tableFixed : ∀ p, (table s).Contains p → ¬fixedRegion base p
  stackRead : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (table s).Contains p → s.mem.canWrite p 1 = true
  poolRead : ∀ r ∈ Crypto.Kzg.RootsOfUnity.RISCV64.constants (rootsBase base), ∀ p, r.Contains p →
    s.mem.canRead p 1 = true
  permissions : ScopedPermissions (scope base s) s.mem
  wrapperBytes : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  reversalBytes : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s
  rootsBytes : Crypto.Kzg.RootsOfUnity.RISCV64.LinkedCodeLoaded (rootsBase base) s.mem
  wrapperExec : s.mem.canExec base (codeRegion base).bytes = true
  reversalExec : s.mem.canExec (reversalBase base) (reversalRegion base).bytes = true
  rootExec : ∀ r : Routine,
    s.mem.canExec (Crypto.Kzg.RootsOfUnity.RISCV64.codeArea (rootsBase base) r).base
      (Crypto.Kzg.RootsOfUnity.RISCV64.codeArea (rootsBase base) r).bytes = true
  exponentBytes : ∀ i : Fin 4, s.mem.read64 (Crypto.Kzg.RootsOfUnity.RISCV64.exponentAddress (rootsBase base) +
    BitVec.ofNat 64 (8 * i.val)) = Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.RISCV64.oneAddress (rootsBase base)) =
    Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.RISCV64.powerOnePool (rootsBase base)).base =
    Crypto.Kzg.FrInverse.oneWords
  radix : (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.RISCV64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.RISCV64.multiplyPool (rootsBase base)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.RISCV64.multiplyPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

structure Environment (base : Addr) (s : CPU) where
  schedule : MemorySchedule (scope base s).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base s) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  parentPlacement : ChunkCodePlacement riscvInstructions base s.mem
  reversalPlacement : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s.mem
  rootsPlacement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address (rootsBase base)) s.mem
  ram : ∀ p, (scope base s).protected p → RAMWindow p 1

theorem Invocation.frame_valid {base : Addr} {s : CPU} (c : Invocation base s) : (frame s).Valid :=
  stackRegion_valid _ _ c.enoughStack

theorem roots_frame {s t : CPU} (stack : t.reg 2#5 = s.reg 2#5 - 112#64) :
    Crypto.Kzg.RootsOfUnity.RISCV64.stackArea t = regionSlice (frame s) 0 432 := by
  rw [frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change (⟨t.reg 2#5 - 432#64, 432⟩ : Region) = ⟨s.reg 2#5 - 544#64, 432⟩
  rw [stack, BitVec.sub_sub]
  rfl

end Crypto.Kzg.Domain.RISCV64
