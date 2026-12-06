import Proofs.BlsSecretKey.RISCVTrace
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ModularAdd.ARMMemory

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset allPerm_true_iff)
open Crypto.Poly1305.RISCV64 (LeafGrants LeafImage loaded)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def codeRegion (base : Addr) : Region := ⟨base, byteLength instructions + 2⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def tableRegion (s : CPU) : Region := ⟨modulusAddress s, 32⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (inputRegion s).Contains p ∨ (tableRegion s).Contains p
  exclusive p := (outputRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  image : loaded instructions base cpu
  codeExtent : (codeRegion base).Valid
  inputExtent : (inputRegion cpu).Valid
  outputExtent : (outputRegion cpu).Valid
  tableExtent : (tableRegion cpu).Valid
  baseAligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  tableAligned : (tableRegion cpu).base.toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputKey : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputTable : (outputRegion cpu).Disjoint (tableRegion cpu)
  executable : cpu.mem.canExec base (codeRegion base).bytes = true
  readable : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  constants : ∀ p, (tableRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  modulus : validModulus cpu
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)

theorem Invocation.grants {base : Addr} (c : Invocation base) : LeafGrants entryImage base c.cpu := by
  refine ⟨c.baseAligned, ?_, ?_, Nat.mod_one _, c.outputAligned, ?_⟩
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro i bound
    exact (allPerm_true_iff _ _ _ _).mp c.executable i (by
      change i < byteLength instructions at bound
      change i < byteLength instructions + 2
      omega)
  · have read := caller_region_read _ _ c.inputExtent c.readable 0 32 (Nat.le_refl 32)
    simpa [LeafImage.source, entryImage, inputRegion] using read
  · have write := caller_region_write _ _ c.outputExtent c.writable 0 32 (Nat.le_refl 32)
    simpa [LeafImage.target, entryImage, outputRegion] using write

theorem Invocation.table {base : Addr} (c : Invocation base) :
    c.cpu.mem.canRead (modulusAddress c.cpu) 32 = true := by
  have read := caller_region_read _ _ c.tableExtent c.constants 0 32 (Nat.le_refl 32)
  simpa [tableRegion] using read

theorem Invocation.code_held {base : Addr} (c : Invocation base) (i : Nat) (inside : i < byteLength instructions) :
    (scope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.codeExtent i (by change i < byteLength instructions + 2; omega)))

def Invocation.key {base : Addr} (c : Invocation base) : KeyBytes :=
  digestAt c.cpu.mem (c.cpu.reg 10#5)

def Invocation.accepted {base : Addr} (c : Invocation base) : Bool := (reference c.key).isSome

theorem Invocation.accepted_correct {base : Addr} (c : Invocation base) :
    c.accepted = true ↔ validKey c.cpu := by
  unfold Invocation.accepted
  rw [reference_eq]
  change (if validKey c.cpu then some (toLE 32 (keyValue c.key)) else none).isSome = true ↔ _
  by_cases h : validKey c.cpu <;> simp [h]

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = BlsSecretKey.status c.key
  output : ∀ bytes, reference c.key = some bytes →
    toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value = bytes
  returns : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∈ ([2, 8, 9] ++ List.range' 18 10 : List Nat),
    out.reg (BitVec.ofNat 5 r) = c.cpu.reg (BitVec.ofNat 5 r)
  frame : ∀ p, (scope base c.cpu).protected p →
    (reference c.key = none ∨ ¬(outputRegion c.cpu).Contains p) → out.mem.cells p = c.cpu.mem.cells p

end Crypto.BlsSecretKey.RISCV64
