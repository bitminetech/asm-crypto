import Proofs.KzgCosetFft.RISCVCode
import Proofs.KzgCosetFft.Reference
import Proofs.KzgEvalToCoeff.RISCVNested
import Proofs.KzgShiftVals.RISCVEqual
import Proofs.KzgRootsOfUnity.Qualified.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr)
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

def degree (s : CPU) := Nat.log2 (s.mem.read64 (s.reg 11#5)).toNat
def backward (s : CPU) := s.mem.read64 (s.reg 13#5) != 0#64
def args (s : CPU) := Fft.RISCV64.request s (degree s) (backward s)

def poly (s : CPU) := (args s).state
def table (s : CPU) := (args s).roots
def frame (s : CPU) := stackRegion (s.reg 2#5) 368
def saves (s : CPU) := regionSlice (frame s) 256 112
def fftFrame (s : CPU) : Stack := ⟨s.reg 2#5 - 112#64,176,80,112⟩

def transformBase (base : Addr) (delta : Int) := fftBase base + BitVec.ofInt 64 delta
def fftRegions (base : Addr) : List Region :=
  let mul := transformBase base Crypto.Kzg.Fft.Image.riscvMulDelta
  [⟨fftBase base,340⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.riscvAddDelta,byteLength Crypto.Kzg.FrAdd.riscvInstructions + 2⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.riscvSubDelta,byteLength Crypto.Kzg.FrSub.riscvInstructions + 2⟩,
   Crypto.Kzg.FrMul.RISCV64.codeRegion mul,
   ⟨mul + BitVec.ofNat 64 Crypto.Kzg.FrMul.riscvModulusOffset,40⟩]

def reversalBase (base : Addr) := Fft.RISCV64.reversalBase (fftBase base)
def strideRegion (base : Addr) : Region :=
  ⟨fftBase base + BitVec.ofInt 64 (Fft.Image.riscvStrideDelta),8⟩
def codeRegion (base : Addr) : Region := ⟨base,byteLength riscvInstructions + 2⟩
def factorRegion (base : Addr) (inv : Bool) : Region :=
  ⟨inputAddress base (if inv then riscvInverseFactor else riscvForwardFactor),32⟩
def reversalRegion (base : Addr) : Region :=
  ⟨reversalBase base, byteLength Crypto.KzgBitReversal.riscvInstructions + 2⟩


def shiftRegions (base : Addr) := [ShiftVals.RISCV64.poolArea (shiftBase base),ShiftVals.RISCV64.oneArea (shiftBase base)]

def constants (base : Addr) (s : CPU) : List Region :=

  (args s).length :: (args s).mode :: table s :: strideRegion base ::
  factorRegion base false :: factorRegion base true :: (fftRegions base ++ shiftRegions base)

def fixedRegion (base : Addr) (s : CPU) (p : Addr) : Prop :=
  (codeRegion base).Contains p ∨ (reversalRegion base).Contains p ∨
    (∃ tag, (ShiftVals.RISCV64.imageArea (shiftBase base) tag).Contains p) ∨
    (∃ area ∈ constants base s, area.Contains p)

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := fixedRegion base s p
  exclusive p := (frame s).Contains p ∨ (poly s).Contains p

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  wrapperAlign : base.toNat % 2 = 0
  enoughStack : 368 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  returnAlign : (s.reg 1#5).toNat % 2 = 0
  valid : (args s).Valid
  aligned : (args s).Aligned
  inputs : (args s).Inputs s.mem
  stackPoly : (frame s).Disjoint (poly s)
  tablePoly : (table s).Disjoint (poly s)
  stackTable : (frame s).Disjoint (table s)
  poolValid : ∀ r ∈ constants base s, r.Valid
  strideAlign : (strideRegion base).base.toNat % 8 = 0
  reverseStride : s.mem.read64 (strideRegion base).base = 32#64
  factorAlign : ∀ i, (factorRegion base i).base.toNat % 8 = 0
  factors : ∀ i, (readLimbs s.mem (factorRegion base i).base).value = factor i
  polyFixed : ∀ p, (poly s).Contains p → ¬fixedRegion base s p
  stackFixed : ∀ p, (frame s).Contains p → ¬fixedRegion base s p
  codeValid : (codeRegion base).Valid
  reversalValid : (reversalRegion base).Valid
  wrapperBytes : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  wrapperExec : s.mem.canExec base (codeRegion base).bytes = true
  suffix : ∀ j : Fin 2, s.mem.read8 (base + BitVec.ofNat 64 (120+j.val)) = BitVec.ofNat 8 (riscvFetchSuffix[j.val]'(by have := j.isLt;exact this)).toNat
  stackRead : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  polyRead : ∀ p, (poly s).Contains p → s.mem.canRead p 1 = true
  polyWrite : ∀ p, (poly s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  poolRead : ∀ r ∈ constants base s, ∀ p, r.Contains p → s.mem.canRead p 1 = true

structure Handoff (base : Addr) (s u : CPU) : Prop where
  pc : u.pc = fftBase base
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  request : Fft.RISCV64.request u (degree s) (backward s) = args s
  inputs : (args s).Inputs u.mem
  link : u.reg 1#5 = base + (if backward s then 74#64 else 68#64)
  fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : Handoff base s u)

theorem Invocation.frame_valid (c : Invocation base s) : (frame s).Valid :=
  stackRegion_valid _ _ c.enoughStack

theorem order_listed : (args s).length ∈ constants base s := by simp [constants]
theorem flag_listed : (args s).mode ∈ constants base s := by simp [constants]
theorem stride_listed : strideRegion base ∈ constants base s := by simp [constants]
theorem table_listed : table s ∈ constants base s := by simp [constants]

theorem fft_listed {r : Region} (hit : r ∈ fftRegions base) : r ∈ constants base s := by
  simp [constants,hit]

include h in
theorem Handoff.stack_eq : Fft.RISCV64.layoutAt u = fftFrame s := by
  unfold Fft.RISCV64.layoutAt
  rw [h.stack]
  rfl

theorem fft_partition (s : CPU) :
    (fftFrame s).area = regionSlice (frame s) 0 256 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 112#64 - 256#64,256⟩ : Region) = ⟨s.reg 2#5 - 368#64,256⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem Invocation.fft_inside (p : Addr) (hit : (fftFrame s).area.Contains p) : (frame s).Contains p := by
  rw [fft_partition] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0+256 ≤ 368;decide) _ hit

theorem Invocation.fft_away (p : Addr) (hit : (saves s).Contains p) :
    ¬(fftFrame s).area.Contains p := by
  rw [fft_partition]
  exact fun q => regionSlices_disjoint (frame s) 0 256 256 112 c.frame_valid
    (by decide) (by change 256+112 ≤ 368;decide) p ⟨q,hit⟩

theorem Invocation.fft_layout : Layout (args s) (fftFrame s) := by
  have room := c.enoughStack
  have align := c.stackAlign
  refine ⟨c.valid,c.aligned,⟨?_,by simp [fftFrame]⟩,?_,?_,by simp [fftFrame]⟩
  · change 256 ≤ (s.reg 2#5 - 112#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat;omega)]
    change 256 ≤ (s.reg 2#5).toNat - 112
    omega
  · change (s.reg 2#5 - 112#64 - 176#64).toNat % 16 = 0
    rw [BitVec.sub_sub,BitVec.toNat_sub_of_le (by change 288 ≤ (s.reg 2#5).toNat;omega)]
    change ((s.reg 2#5).toNat - 288) % 16 = 0
    omega
  · rintro p ((tab | n | f) | hit) stack
    · exact c.stackTable p ⟨c.fft_inside p stack,tab⟩
    · exact c.stackFixed p (c.fft_inside p stack) (.inr (.inr (.inr ⟨_,order_listed,n⟩)))
    · exact c.stackFixed p (c.fft_inside p stack) (.inr (.inr (.inr ⟨_,flag_listed,f⟩)))
    · exact c.stackPoly p ⟨c.fft_inside p stack,hit⟩

include h
theorem Handoff.literal {r : Region} (l : r ∈ constants base s) (sz : r.bytes = 8) :
    u.mem.read64 r.base = s.mem.read64 r.base := by
  apply read64_eq_of_cells
  intro j
  have inside := caller_region_contains_offset _ (c.poolValid _ l) j.val (by rw [sz]; exact j.isLt)
  exact h.fixed _ (.inr (.inr (.inr ⟨_,l,inside⟩)))

end Crypto.Kzg.CosetFft.RISCV64
