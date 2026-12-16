import Proofs.KzgExtendedCells.Padding
import Proofs.KzgExtendedCells.Cells
import Proofs.KzgFft.ARMRuntime
import Proofs.KzgExtendedCells.ARMCode
import Proofs.KzgFrPow.ARMSetup
import Proofs.KzgFrFromU64.ARMEqual
import Proofs.KzgExtendedCells.ARMEncodeRun
import Proofs.KzgRootsOfUnity.Qualified.ARMEqual
import Proofs.HMACSHA256.RegionSlice
import Proofs.ARM64.ImportedMemoryLocality

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)


def frame (s : State) := stackRegion s.sp 464
def savedArea (s : State) := regionSlice (frame s) 368 96
def coeff (s : State) := Crypto.Kzg.RootsOfUnity.outputRegion (s.readReg64 .x0) 4096
def output (s : State) := Crypto.Kzg.RootsOfUnity.outputRegion (s.readReg64 .x3) 8192
def poly (s : State) := Crypto.Kzg.RootsOfUnity.outputRegion (s.readReg64 .x1) 8192
def inverseFlag (base : Word) : Region := ⟨inputAddress base arm64InverseDelta,8⟩
def transformBase (base : Word) (delta : Int) := fftBase base + BitVec.ofInt 64 delta
def encoderRegions (base : Word) : List Region :=
  [Crypto.Kzg.FrToBytes.ARM64.codeRegion (encodeBase base),
   Crypto.Kzg.FrToBytes.ARM64.canonicalRegion (encodeBase base),
   Crypto.Kzg.FrToBytes.ARM64.multiplyRegion (encodeBase base),
   Crypto.Kzg.FrToBytes.ARM64.constantsRegion (encodeBase base)]

def fftRegions (base : Word) : List Region :=
  let mul := transformBase base Crypto.Kzg.Fft.Image.arm64MulDelta
  [inverseFlag base, ⟨fftBase base,368⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.arm64AddDelta,96⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.arm64SubDelta,96⟩,
   Crypto.Kzg.FrMul.ARM64.programRegion mul,
   ⟨mul + BitVec.ofNat 64 Crypto.Kzg.FrMul.arm64ModulusOffset,40⟩] ++ encoderRegions base

def table (s : State) := Crypto.Kzg.RootsOfUnity.outputRegion (s.readReg64 .x2) 8192
def codeRegion (base : Word) : Region := ⟨base, 192⟩
def input (base : Word) (delta : Int) : Region := ⟨inputAddress base delta, 8⟩

def localStack (s : State) := s.sp - 96#64

def rootsReferenceCpu (base : Word) (s : State) : State :=
  s.writeReg64 .x0 (inputAddress base arm64RootsOrderDelta)

def fixedRegions (base : Word) (s : State) : List Region :=
  codeRegion base :: Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ::
  input base arm64ReversalOrderDelta :: input base arm64ReversalStrideDelta ::
  Crypto.Kzg.RootsOfUnity.Qualified.ARM64.fixedRegions (rootsBase base) (rootsReferenceCpu base s) ++ fftRegions base ++ [coeff s]

def scope (base : Word) (s : State) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (frame s).Contains p ∨ (table s).Contains p ∨ (poly s).Contains p ∨ (output s).Contains p

structure Invocation (base : Word) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  rootsAlign : (rootsBase base).toNat % 8 = 0
  returnAlign : (s.readReg64 .lr).toNat % 4 = 0
  enoughStack : 464 ≤ s.sp.toNat
  stackAlign : s.sp.toNat % 16 = 0
  tableAlign : (s.readReg64 .x2).toNat % 8 = 0
  tableValid : (table s).Valid
  polyValid : (poly s).Valid
  polyAligned : (s.readReg64 .x1).toNat % 8 = 0
  canonicalInput : Crypto.Kzg.Fft.Canonical (coeff s) s.mem 4096
  coeffAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x3).toNat % 8 = 0
  outputValid : (output s).Valid
  outputPoly : (output s).Disjoint (poly s)
  outputTable : (output s).Disjoint (table s)
  stackOutput : (frame s).Disjoint (output s)
  outputFixed : ∀ r ∈ fixedRegions base s, (output s).Disjoint r
  outputRead : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  stackPoly : (frame s).Disjoint (poly s)
  tablePoly : (table s).Disjoint (poly s)
  polyFixed : ∀ r ∈ fixedRegions base s, (poly s).Disjoint r
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : s.mem.read64 (inverseFlag base).base = 0#64
  polyRead : ∀ p, (poly s).Contains p → s.mem.canRead p 1 = true
  polyWrite : ∀ p, (poly s).Contains p → s.mem.canWrite p 1 = true
  fixedValid : ∀ r ∈ fixedRegions base s, r.Valid
  stackTable : (frame s).Disjoint (table s)
  stackFixed : ∀ r ∈ fixedRegions base s, (frame s).Disjoint r
  tableFixed : ∀ r ∈ fixedRegions base s, (table s).Disjoint r
  stackRead : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (table s).Contains p → s.mem.canWrite p 1 = true
  fixedRead : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  code : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  rootsOrderAlignment : (input base arm64RootsOrderDelta).base.toNat % 8 = 0
  reversalOrderAlignment : (input base arm64ReversalOrderDelta).base.toNat % 8 = 0
  reversalStrideAlignment : (input base arm64ReversalStrideDelta).base.toNat % 8 = 0
  rootsOrder : s.mem.read64 (input base arm64RootsOrderDelta).base = 8192
  reversalOrder : s.mem.read64 (input base arm64ReversalOrderDelta).base = 8192
  reversalStride : s.mem.read64 (input base arm64ReversalStrideDelta).base = 32
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.exponentAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  oneBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.rootOne (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.ARM64.oneRegion (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.powerBase (rootsBase base))).base =
    Crypto.Kzg.FrInverse.oneWords
  radixBytes : (readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base = Crypto.Kzg.FrSub.modulusWords
  inverseBytes : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

theorem Invocation.frame_valid {base : Word} {s : State} (c : Invocation base s) :
    (frame s).Valid :=
  stackRegion_valid _ _ c.enoughStack

theorem saved_base (s : State) : (savedArea s).base = localStack s := by
  unfold savedArea frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.saved_valid {base : Word} {s : State} (c : Invocation base s) :
    (savedArea s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 464 ≤ 464; decide)

theorem Invocation.saved_inside {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (savedArea s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change _ ≤ 464; decide)

theorem Invocation.local_width {base : Word} {s : State} (c : Invocation base s) :
    (localStack s).toNat = s.sp.toNat - 96 := by
  rw [localStack, BitVec.toNat_sub_of_le (by have := c.enoughStack; change 96 ≤ s.sp.toNat; omega)]
  rfl

theorem Invocation.local_aligned {base : Word} {s : State} (c : Invocation base s) :
    (localStack s).toNat % 16 = 0 := by
  rw [c.local_width]
  have := c.enoughStack
  have := c.stackAlign
  omega

theorem Invocation.saves {base : Word} {s : State} (c : Invocation base s) : SaveGrants s := by
  have entry : s.spAligned = true := by
    simp [Arm64.State.spAligned, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.stackAlign]
  refine ⟨entry, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned, ?_⟩
  intro i
  change s.mem.canWrite (localStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [← saved_base]
  exact caller_region_write _ _ c.saved_valid (fun p hit => c.stackWrite p (c.saved_inside p hit)) _ _
    (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem Invocation.root_stack_inside {base : Word} {s : State} (c : Invocation base s)
    {entry : State} (stack : entry.sp = localStack s) :
    ∀ p, (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.frameArea entry).Contains p → (frame s).Contains p := by
  have area : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.frameArea entry = regionSlice (frame s) 0 368 := by
    rw [frame, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨entry.sp - 368#64, 368⟩ : Region) = ⟨s.sp - 464#64, 368⟩
    rw [stack, localStack, BitVec.sub_sub]
    rfl
  rw [area]
  exact regionSlice_inside _ _ _ c.frame_valid (by change _ ≤ 464; decide)

end Crypto.Kzg.ExtendedCells.ARM64
