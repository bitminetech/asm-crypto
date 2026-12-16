import Proofs.KzgExtendedCells.Padding
import Proofs.KzgExtendedCells.Cells
import Proofs.KzgFft.RISCVRuntime
import Proofs.KzgExtendedCells.RISCVCode
import Proofs.KzgExtendedCells.RISCVEncodeRun
import Proofs.KzgRootsOfUnity.Qualified.RISCVEqual
import Proofs.KzgBitReversal.RISCV64Equal

set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.Baseline (Region BorrowScope AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine)
open Crypto.RISCV64.SailPort

def frame (s : CPU) := stackRegion (s.reg 2#5) 592
def coeff (s : CPU) := Crypto.Kzg.RootsOfUnity.outputRegion (s.reg 10#5) 4096
def output (s : CPU) := Crypto.Kzg.RootsOfUnity.outputRegion (s.reg 13#5) 8192
def poly (s : CPU) := Crypto.Kzg.RootsOfUnity.outputRegion (s.reg 11#5) 8192
def inverseFlag (base : Addr) : Region := ⟨inputAddress base riscvInverseDelta,8⟩
def transformBase (base : Addr) (delta : Int) := fftBase base + BitVec.ofInt 64 delta
def encoderRegions (base : Addr) : List Region :=
  [Crypto.Kzg.FrToBytes.RISCV64.imageRegion (encodeBase base) .wrapper,
   Crypto.Kzg.FrToBytes.RISCV64.imageRegion (encodeBase base) (.child .canonical),
   Crypto.Kzg.FrToBytes.RISCV64.imageRegion (encodeBase base) (.child .multiply),
   Crypto.Kzg.FrToBytes.RISCV64.constantsRegion (encodeBase base)]

def fftRegions (base : Addr) : List Region :=
  let mul := transformBase base Crypto.Kzg.Fft.Image.riscvMulDelta
  [inverseFlag base, ⟨fftBase base,340⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.riscvAddDelta,byteLength Crypto.Kzg.FrAdd.riscvInstructions + 2⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.riscvSubDelta,byteLength Crypto.Kzg.FrSub.riscvInstructions + 2⟩,
   Crypto.Kzg.FrMul.RISCV64.codeRegion mul,
   ⟨mul + BitVec.ofNat 64 Crypto.Kzg.FrMul.riscvModulusOffset,40⟩] ++ encoderRegions base

def table (s : CPU) := Crypto.Kzg.RootsOfUnity.outputRegion (s.reg 12#5) 8192
def saves (s : CPU) := regionSlice (frame s) 480 112
def codeRegion (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def reversalRegion (base : Addr) : Region :=
  ⟨reversalBase base, byteLength Crypto.KzgBitReversal.riscvInstructions + 2⟩

def rootsReferenceCpu (base : Addr) (s : CPU) : CPU := s.put 10#5 (inputAddress base riscvRootsOrderDelta)

def constants (base : Addr) (s : CPU) : List Region :=
  [⟨inputAddress base riscvReversalOrderDelta, 8⟩, ⟨inputAddress base riscvReversalStrideDelta, 8⟩] ++
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants (rootsBase base)
      (rootsReferenceCpu base s) ++ fftRegions base ++ [coeff s]

def fixedRegion (base : Addr) (s : CPU) (p : Addr) : Prop :=
  (codeRegion base).Contains p ∨ (reversalRegion base).Contains p ∨
    (∃ tag, (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) tag).Contains p) ∨
    (∃ area ∈ constants base s, area.Contains p)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared := fixedRegion base s
  exclusive p := (frame s).Contains p ∨ (table s).Contains p ∨ (poly s).Contains p ∨ (output s).Contains p

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  wrapperAlign : base.toNat % 2 = 0
  enoughStack : 592 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  returnAlign : (s.reg 1#5).toNat % 2 = 0
  tableAlign : (s.reg 12#5).toNat % 8 = 0
  rootsAlign : (rootsBase base).toNat % 8 = 0
  inputAlign : (inputAddress base riscvRootsOrderDelta).toNat % 8 = 0
  orderAlign : (inputAddress base riscvReversalOrderDelta).toNat % 8 = 0
  strideAlign : (inputAddress base riscvReversalStrideDelta).toNat % 8 = 0
  rootOrder : s.mem.read64 (inputAddress base riscvRootsOrderDelta) = 8192#64
  reverseOrder : s.mem.read64 (inputAddress base riscvReversalOrderDelta) = 8192#64
  reverseStride : s.mem.read64 (inputAddress base riscvReversalStrideDelta) = 32#64
  tableValid : (table s).Valid
  polyValid : (poly s).Valid
  polyAligned : (s.reg 11#5).toNat % 8 = 0
  canonicalInput : Crypto.Kzg.Fft.Canonical (coeff s) s.mem 4096
  coeffAligned : (s.reg 10#5).toNat % 8 = 0
  outputAligned : (s.reg 13#5).toNat % 8 = 0
  outputValid : (output s).Valid
  outputPoly : (output s).Disjoint (poly s)
  outputTable : (output s).Disjoint (table s)
  stackOutput : (frame s).Disjoint (output s)
  outputFixed : ∀ p, (output s).Contains p → ¬fixedRegion base s p
  outputRead : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  stackPoly : (frame s).Disjoint (poly s)
  tablePoly : (table s).Disjoint (poly s)
  polyFixed : ∀ p, (poly s).Contains p → ¬fixedRegion base s p
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : s.mem.read64 (inverseFlag base).base = 0#64
  polyRead : ∀ p, (poly s).Contains p → s.mem.canRead p 1 = true
  polyWrite : ∀ p, (poly s).Contains p → s.mem.canWrite p 1 = true
  codeValid : (codeRegion base).Valid
  reversalValid : (reversalRegion base).Valid
  rootCodeValid : ∀ r : Routine, (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).Valid
  poolValid : ∀ r ∈ constants base s, r.Valid
  stackTable : (frame s).Disjoint (table s)
  stackFixed : ∀ p, (frame s).Contains p → ¬fixedRegion base s p
  tableFixed : ∀ p, (table s).Contains p → ¬fixedRegion base s p
  stackRead : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (table s).Contains p → s.mem.canWrite p 1 = true
  poolRead : ∀ r ∈ constants base s, ∀ p, r.Contains p →
    s.mem.canRead p 1 = true
  encoderBytes : ∀ r : Crypto.Kzg.FrToBytes.RISCV64.Image, Crypto.Poly1305.RISCV64.loaded r.bytes (r.address (encodeBase base)) s
  encoderExec : ∀ r : Crypto.Kzg.FrToBytes.RISCV64.Image,
    s.mem.canExec (r.address (encodeBase base)) (Crypto.Kzg.FrToBytes.RISCV64.imageRegion (encodeBase base) r).bytes = true
  wrapperBytes : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  reversalBytes : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s
  rootsBytes : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedCodeLoaded (rootsBase base) s.mem
  wrapperExec : s.mem.canExec base (codeRegion base).bytes = true
  reversalExec : s.mem.canExec (reversalBase base) (reversalRegion base).bytes = true
  rootExec : ∀ r : Routine,
    s.mem.canExec (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).base
      (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).bytes = true
  exponentBytes : ∀ i : Fin 4, s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.exponentAddress (rootsBase base) +
    BitVec.ofNat 64 (8 * i.val)) = Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.oneAddress (rootsBase base)) =
    Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.powerOnePool (rootsBase base)).base =
    Crypto.Kzg.FrInverse.oneWords
  radix : (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

structure Environment (base : Addr) (s : CPU) where
  schedule : MemorySchedule (scope base s).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base s) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  encoderPlacement : ∀ r : Crypto.Kzg.FrToBytes.RISCV64.Image, ChunkCodePlacement r.bytes (r.address (encodeBase base)) s.mem
  parentPlacement : ChunkCodePlacement riscvInstructions base s.mem
  reversalPlacement : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s.mem
  rootsPlacement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address (rootsBase base)) s.mem
  ram : ∀ p, (scope base s).protected p → RAMWindow p 1

theorem Invocation.frame_valid {base : Addr} {s : CPU} (c : Invocation base s) : (frame s).Valid :=
  stackRegion_valid _ _ c.enoughStack

theorem roots_frame {s t : CPU} (stack : t.reg 2#5 = s.reg 2#5 - 112#64) :
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.stackArea t = regionSlice (frame s) 0 480 := by
  rw [frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  change (⟨t.reg 2#5 - 480#64, 480⟩ : Region) = ⟨s.reg 2#5 - 592#64, 480⟩
  rw [stack, BitVec.sub_sub]
  rfl

end Crypto.Kzg.ExtendedCells.RISCV64
