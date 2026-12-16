import Proofs.KzgCosetFft.X86Code
import Proofs.KzgCosetFft.Reference
import Proofs.KzgEvalToCoeff.X86Nested
import Proofs.KzgShiftVals.X86Equal
import Proofs.KzgRootsOfUnity.Qualified.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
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
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
def Profile.adx : Profile → Bool
  | .baseline => false
  | .sha => true


def degree (s : Cpu) := Nat.log2 ((byteView s.mem).read64 (s.regs.get .rsi)).toNat
def backward (s : Cpu) := (byteView s.mem).read64 (s.regs.get .rcx) != 0#64
def args (s : Cpu) := Fft.X86_64.request s (degree s) (backward s)

def poly (s : Cpu) := (args s).state
def table (s : Cpu) := (args s).roots
def frame (s : Cpu) := stackRegion (s.regs.get .rsp) 272
def outerSaves (s : Cpu) := regionSlice (frame s) 224 48
def childStack (s : Cpu) := s.regs.get .rsp - 64#64
def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def childLink (s : Cpu) := regionSlice (frame s) 208 8
def fftFrame (s : Cpu) : Stack := ⟨childStack s,136,72,48⟩

def transformBase (base : Val) (delta : Int) := fftBase base + BitVec.ofInt 64 delta
def fftRegions (base : Val) : List Region :=
  let mul := transformBase base Crypto.Kzg.Fft.Image.x86MulDelta
  [⟨fftBase base,459⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.x86AddDelta,104⟩,
   ⟨transformBase base Crypto.Kzg.Fft.Image.x86SubDelta,100⟩,
   Crypto.Kzg.FrMul.X86_64.codeRegion mul,
   ⟨mul + BitVec.ofNat 64 Crypto.Kzg.FrMul.x86ModulusOffset,40⟩]

def reversalBase (profile : Profile) (base : Val) := Fft.X86_64.reversalBase profile.adx (fftBase base)
def strideRegion (profile : Profile) (base : Val) : Region :=
  ⟨fftBase base + BitVec.ofInt 64 (Fft.X86_64.strideDelta profile.adx),8⟩
def codeRegion (profile : Profile) (base : Val) : Region := ⟨base,byteLength profile.bytes⟩
def factorRegion (base : Val) (inv : Bool) : Region :=
  ⟨inputAddress base (if inv then x86InverseFactor else x86ForwardFactor),32⟩

def shiftRegions (base : Val) := [ShiftVals.X86_64.codeArea (shiftBase base),FrMul.X86_64.codeRegion (ShiftVals.X86_64.multiplyBase (shiftBase base)),
     FrMul.X86_64.poolRegion (ShiftVals.X86_64.multiplyBase (shiftBase base)), ShiftVals.X86_64.literalArea (shiftBase base)]

def fixedRegions (profile : Profile) (base : Val) (s : Cpu) : List Region :=
  incoming s :: codeRegion profile base :: Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base) ::
  (args s).length :: (args s).mode :: table s :: strideRegion profile base ::
  factorRegion base false :: factorRegion base true :: (fftRegions base ++ shiftRegions base)

def scope (profile : Profile) (base : Val) (s : Cpu) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions profile base s, r.Contains p
  exclusive p := (frame s).Contains p ∨ (poly s).Contains p

structure Invocation (profile : Profile) (base : Val) (s : Cpu) where
  authority : Authority
  pc : s.rip = base
  live : s.ms = none
  stackSpace : 272 ≤ (s.regs.get .rsp).toNat
  align : (s.regs.get .rsp).toNat % 16 = 8
  valid : (args s).Valid
  aligned : (args s).Aligned
  inputs : (args s).Inputs (byteView s.mem)
  stackPoly : (frame s).Disjoint (poly s)
  tablePoly : (table s).Disjoint (poly s)
  frameTable : (frame s).Disjoint (table s)
  fixedValid : ∀ r ∈ fixedRegions profile base s, r.Valid
  strideAligned : (strideRegion profile base).base.toNat % 8 = 0
  reverseStride : (byteView s.mem).read64 (strideRegion profile base).base = 32#64
  factorAlign : ∀ i, (factorRegion base i).base.toNat % 8 = 0
  factors : ∀ i, (readLimbs (byteView s.mem) (factorRegion base i).base).value = factor i
  polyFixed : ∀ r ∈ fixedRegions profile base s, (poly s).Disjoint r
  frameFixed : ∀ r ∈ fixedRegions profile base s, (frame s).Disjoint r
  readable : ∀ p, (scope profile base s).protected p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope profile base s).exclusive p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (scope profile base s) authority
  parentCode : loaded profile.bytes base s
  parentExecute : CodeAuthority profile.bytes base authority
  reversalCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) s
  reversalExecute : CodeAuthority Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) authority
  returnAddress : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  reversal_target : canonical (reversalBase profile base) = true

structure Handoff (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = fftBase base
  stack : u.regs.get .rsp = childStack s
  request : Fft.X86_64.request u (degree s) (backward s) = args s
  inputs : (args s).Inputs (byteView u.mem)
  live : u.ms = none
  link : u.mem.readSize .q (u.regs.get .rsp) = base + (if backward s then 70#64 else 63#64)
  fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p

variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : Handoff profile base s u)

theorem Invocation.frame_valid (c : Invocation profile base s) : (frame s).Valid :=
  stackRegion_valid _ _ c.stackSpace

theorem child_link_base (s : Cpu) : (childLink s).base = childStack s := by
  unfold childLink frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.link_in_frame {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    ∀ p, (childLink s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 208 + 8 ≤ 272; decide)

theorem order_listed : (args s).length ∈ fixedRegions profile base s := by simp [fixedRegions]
theorem flag_listed : (args s).mode ∈ fixedRegions profile base s := by simp [fixedRegions]
theorem stride_listed : strideRegion profile base ∈ fixedRegions profile base s := by simp [fixedRegions]
theorem table_listed : table s ∈ fixedRegions profile base s := by simp [fixedRegions]

theorem fft_listed {r : Region} (hit : r ∈ fftRegions base) : r ∈ fixedRegions profile base s := by
  simp [fixedRegions,hit]

include h in
theorem Handoff.stack_eq : Fft.X86_64.layoutAt u = fftFrame s := by
  unfold Fft.X86_64.layoutAt
  rw [h.stack]
  rfl

theorem fft_partition (s : Cpu) :
    (fftFrame s).area = regionSlice (frame s) 0 208 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.regs.get .rsp - 64#64 - 208#64,208⟩ : Region) = ⟨s.regs.get .rsp - 272#64,208⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem Invocation.fft_inside (p : Val) (hit : (fftFrame s).area.Contains p) : (frame s).Contains p := by
  rw [fft_partition] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 0+208 ≤ 272;decide) _ hit

theorem Invocation.fft_away (p : Val) (hit : (outerSaves s).Contains p) :
    ¬(fftFrame s).area.Contains p := by
  rw [fft_partition]
  exact fun q => regionSlices_disjoint (frame s) 0 208 224 48 c.frame_valid
    (by decide) (by change 224+48 ≤ 272;decide) p ⟨q,hit⟩

theorem Invocation.fft_layout : Layout (args s) (fftFrame s) := by
  have room := c.stackSpace
  have align := c.align
  refine ⟨c.valid,c.aligned,⟨?_,by simp [fftFrame]⟩,?_,?_,by simp [fftFrame]⟩
  · change 208 ≤ (s.regs.get .rsp - 64#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
    change 208 ≤ (s.regs.get .rsp).toNat - 64
    omega
  · change (s.regs.get .rsp - 64#64 - 136#64).toNat % 16 = 0
    rw [BitVec.sub_sub,BitVec.toNat_sub_of_le (by change 200 ≤ (s.regs.get .rsp).toNat;omega)]
    change ((s.regs.get .rsp).toNat - 200) % 16 = 0
    omega
  · rintro p ((tab | n | f) | hit) stack
    · exact c.frameTable p ⟨c.fft_inside p stack,tab⟩
    · exact c.frameFixed _ order_listed p ⟨c.fft_inside p stack,n⟩
    · exact c.frameFixed _ flag_listed p ⟨c.fft_inside p stack,f⟩
    · exact c.stackPoly p ⟨c.fft_inside p stack,hit⟩

include h
theorem Handoff.literal {r : Region} (l : r ∈ fixedRegions profile base s) (sz : r.bytes = 8) :
    (byteView u.mem).read64 r.base = (byteView s.mem).read64 r.base := by
  apply read64_eq_of_cells
  intro j
  have inside := caller_region_contains_offset _ (c.fixedValid _ l) j.val (by rw [sz]; exact j.isLt)
  exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.fixed _ l _ inside)

end Crypto.Kzg.CosetFft.X86_64
