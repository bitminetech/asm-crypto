import Proofs.KzgCosetFft.ARMCode
import Proofs.KzgCosetFft.Reference
import Proofs.KzgEvalToCoeff.ARMNested
import Proofs.KzgShiftVals.ARMEqual
import Proofs.KzgRootsOfUnity.Qualified.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_valid)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def degree (s : State) := Nat.log2 (s.mem.read64 (s.readReg64 .x1)).toNat
def backward (s : State) := s.mem.read64 (s.readReg64 .x3) != 0#64
def args (s : State) := Fft.ARM64.request s (degree s) (backward s)

def poly (s : State) := (args s).state
def table (s : State) := (args s).roots
def frame (s : State) := stackRegion (s.sp) 256
def savedArea (s : State) := regionSlice (frame s) 160 96
def localStack (s : State) := s.sp - 96#64
def fftFrame (s : State) : Stack := ⟨localStack s,160,0,96⟩

def transformBase (base : Word) (delta : Int) := fftBase base + BitVec.ofInt 64 delta
def fftRegions (base : Word) : List Region :=
  let mul := transformBase base Crypto.Kzg.Fft.Image.arm64MulDelta
  [⟨fftBase base,368⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.arm64AddDelta,96⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.arm64SubDelta,96⟩,
   Crypto.Kzg.FrMul.ARM64.programRegion mul,
   ⟨mul + BitVec.ofNat 64 Crypto.Kzg.FrMul.arm64ModulusOffset,40⟩]

def reversalBase (base : Word) := Fft.ARM64.reversalBase (fftBase base)
def strideRegion (base : Word) : Region :=
  ⟨fftBase base + BitVec.ofInt 64 (Fft.Image.arm64StrideDelta),8⟩
def codeRegion (base : Word) : Region := ⟨base,132⟩
def factorRegion (base : Word) (inv : Bool) : Region :=
  ⟨inputAddress base (if inv then arm64InverseFactor else arm64ForwardFactor),32⟩

def shiftRegions (base : Word) := ShiftVals.ARM64.fixedRegions (shiftBase base)

def fixedRegions (base : Word) (s : State) : List Region :=
  codeRegion base :: Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ::
  (args s).length :: (args s).mode :: table s :: strideRegion base ::
  factorRegion base false :: factorRegion base true :: (fftRegions base ++ shiftRegions base)

def scope (base : Word) (s : State) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (frame s).Contains p ∨ (poly s).Contains p

structure Invocation (base : Word) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  returnAlign : (s.readReg64 .lr).toNat % 4 = 0
  enoughStack : 256 ≤ s.sp.toNat
  stackAlign : s.sp.toNat % 16 = 0
  valid : (args s).Valid
  aligned : (args s).Aligned
  inputs : (args s).Inputs s.mem
  stackPoly : (frame s).Disjoint (poly s)
  tablePoly : (table s).Disjoint (poly s)
  stackTable : (frame s).Disjoint (table s)
  fixedValid : ∀ r ∈ fixedRegions base s, r.Valid
  reversalStrideAlignment : (strideRegion base).base.toNat % 8 = 0
  reversalStride : s.mem.read64 (strideRegion base).base = 32#64
  factorAlign : ∀ i, (factorRegion base i).base.toNat % 8 = 0
  factors : ∀ i, (readLimbs s.mem (factorRegion base i).base).value = factor i
  polyFixed : ∀ r ∈ fixedRegions base s, (poly s).Disjoint r
  stackFixed : ∀ r ∈ fixedRegions base s, (frame s).Disjoint r
  stackRead : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  polyRead : ∀ p, (poly s).Contains p → s.mem.canRead p 1 = true
  polyWrite : ∀ p, (poly s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  fixedRead : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  code : ∀ tag, (imageAt base tag).CodeLoaded s.mem

structure Handoff (base : Word) (s u : State) : Prop where
  pc : u.pc = fftBase base
  stack : u.sp = localStack s
  request : Fft.ARM64.request u (degree s) (backward s) = args s
  inputs : (args s).Inputs u.mem
  link : u.readReg64 .lr = base + (if backward s then 88#64 else 80#64)
  live : u.status = .Running
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → u.mem.perm p = s.mem.perm p

variable {base : Word} {s u : State} (c : Invocation base s) (h : Handoff base s u)

theorem Invocation.frame_valid (c : Invocation base s) : (frame s).Valid :=
  stackRegion_valid _ _ c.enoughStack

theorem order_listed : (args s).length ∈ fixedRegions base s := by simp [fixedRegions]
theorem flag_listed : (args s).mode ∈ fixedRegions base s := by simp [fixedRegions]
theorem stride_listed : strideRegion base ∈ fixedRegions base s := by simp [fixedRegions]
theorem table_listed : table s ∈ fixedRegions base s := by simp [fixedRegions]

theorem fft_listed {r : Region} (hit : r ∈ fftRegions base) : r ∈ fixedRegions base s := by
  simp [fixedRegions,hit]

include h in
theorem Handoff.stack_eq : Fft.ARM64.layoutAt u = fftFrame s := by
  unfold Fft.ARM64.layoutAt
  rw [h.stack]
  rfl

theorem fft_partition (s : State) :
    (fftFrame s).area = regionSlice (frame s) 0 160 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 96#64 - 160#64,160⟩ : Region) = ⟨s.sp - 256#64,160⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem Invocation.fft_inside (p : Word) (hit : (fftFrame s).area.Contains p) : (frame s).Contains p := by
  rw [fft_partition] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0+160 ≤ 256;decide) _ hit

theorem Invocation.fft_away (p : Word) (hit : (savedArea s).Contains p) :
    ¬(fftFrame s).area.Contains p := by
  rw [fft_partition]
  exact fun q => regionSlices_disjoint (frame s) 0 160 160 96 c.frame_valid
    (by decide) (by change 160+96 ≤ 256;decide) p ⟨q,hit⟩

theorem Invocation.fft_layout : Layout (args s) (fftFrame s) := by
  have room := c.enoughStack
  have align := c.stackAlign
  refine ⟨c.valid,c.aligned,⟨?_,by simp [fftFrame]⟩,?_,?_,by simp [fftFrame]⟩
  · change 160 ≤ (s.sp - 96#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ (s.sp).toNat;omega)]
    change 160 ≤ (s.sp).toNat - 96
    omega
  · change (s.sp - 96#64 - 160#64).toNat % 16 = 0
    rw [BitVec.sub_sub,BitVec.toNat_sub_of_le (by change 256 ≤ (s.sp).toNat;omega)]
    change ((s.sp).toNat - 256) % 16 = 0
    omega
  · rintro p ((tab | n | f) | hit) stack
    · exact c.stackTable p ⟨c.fft_inside p stack,tab⟩
    · exact c.stackFixed _ order_listed p ⟨c.fft_inside p stack,n⟩
    · exact c.stackFixed _ flag_listed p ⟨c.fft_inside p stack,f⟩
    · exact c.stackPoly p ⟨c.fft_inside p stack,hit⟩

theorem Invocation.local_aligned : (localStack s).toNat % 16 = 0 := by
  have := c.enoughStack
  have := c.stackAlign
  unfold localStack
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ s.sp.toNat;omega)]
  change (s.sp.toNat - 96) % 16 = 0
  omega

include h
theorem Handoff.literal {r : Region} (l : r ∈ fixedRegions base s) (sz : r.bytes = 8) :
    u.mem.read64 r.base = s.mem.read64 r.base := by
  apply read64_eq_of_cells
  intro j
  have inside := caller_region_contains_offset _ (c.fixedValid _ l) j.val (by rw [sz]; exact j.isLt)
  exact h.fixed _ l _ inside

end Crypto.Kzg.CosetFft.ARM64
