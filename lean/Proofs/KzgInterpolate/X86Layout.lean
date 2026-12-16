import Proofs.KzgInterpolate.X86Handoff
import Proofs.KzgFft.X86Equal
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)

def args (profile : Profile) (base : Val) (s : Cpu) : Request :=
  ⟨s.regs.get .rdi,(orderRegion profile base).base,s.regs.get .rdx,(inverseFlag profile base).base,6,true⟩

def fftFrame (s : Cpu) : Stack := ⟨childStack s,136,72,48⟩

variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : Handoff profile base s u)

theorem order_listed : orderRegion profile base ∈ fixedRegions profile base s := by
  simp [fixedRegions]

theorem stride_listed : strideRegion profile base ∈ fixedRegions profile base s := by
  simp [fixedRegions]

theorem fft_listed {r : Region} (hit : r ∈ fftRegions profile base) : r ∈ fixedRegions profile base s := by
  simp [fixedRegions,hit]

theorem flag_listed : inverseFlag profile base ∈ fixedRegions profile base s :=
  fft_listed (by simp [fftRegions])

include h in
theorem Handoff.request : Fft.X86_64.request u 6 true = args profile base s := by
  unfold Fft.X86_64.request
  rw [h.dest,h.length,h.roots,h.flag]
  rfl

include h in
theorem Handoff.stack_eq : Fft.X86_64.layoutAt u = fftFrame s := by
  unfold Fft.X86_64.layoutAt
  rw [h.stack]
  rfl

theorem fft_partition (s : Cpu) :
    (fftFrame s).area = regionSlice (frame s) 120 208 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.regs.get .rsp - 64#64 - 208#64,208⟩ : Region) = ⟨s.regs.get .rsp - 272#64,208⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem Invocation.fft_inside (p : Val) (hit : (fftFrame s).area.Contains p) : (frame s).Contains p := by
  rw [fft_partition] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 120+208 ≤ 392;decide) _ hit

theorem Invocation.fft_away (p : Val) (hit : (outerSaves s).Contains p) :
    ¬(fftFrame s).area.Contains p := by
  rw [fft_partition]
  exact fun q => regionSlices_disjoint (frame s) 120 208 344 48 c.frame_valid
    (by decide) (by change 344+48 ≤ 392;decide) p ⟨q,hit⟩

theorem Invocation.fft_layout : Layout (args profile base s) (fftFrame s) := by
  have room := c.stackSpace
  have align := c.align
  refine ⟨⟨by change 1 ≤ 6;decide,by change 64*32 < 2^64;decide,c.polyValid,c.tableValid,c.fixedValid _ order_listed,c.fixedValid _ flag_listed,?_⟩,
    ⟨c.polyAligned,c.orderAligned,c.destinationAligned,c.flagAlign⟩,⟨?_,by simp [fftFrame]⟩,?_,?_,by simp [fftFrame]⟩
  · rintro p (tab | n | f) hit
    · exact c.tablePoly p ⟨tab,hit⟩
    · exact c.polyFixed _ order_listed p ⟨hit,n⟩
    · exact c.polyFixed _ flag_listed p ⟨hit,f⟩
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

theorem Handoff.inputs : (args profile base s).Inputs (byteView u.mem) := by
  refine ⟨?_,(h.literal c flag_listed rfl).trans c.flagValue,
    canonical_reversal h.buffers.reordered c.canonicalInput,canonical_table h.buffers.roots⟩
  apply (h.literal c order_listed rfl).trans
  rw [← byteView_read64]
  exact c.reverseOrder

end Crypto.Kzg.Interpolate.X86_64
