import Proofs.KzgEvalToCoeff.RISCVHandoff
import Proofs.KzgFft.RISCVEqual
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.EvalToCoeff.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)

def orderRegion (base : Addr) : Region := ⟨inputAddress base riscvReversalOrderDelta,8⟩
def strideRegion (base : Addr) : Region := ⟨inputAddress base riscvReversalStrideDelta,8⟩

def args (base : Addr) (s : CPU) : Request :=
  ⟨s.reg 10#5,(orderRegion base).base,s.reg 11#5,(inverseFlag base).base,12,true⟩

def fftFrame (s : CPU) : Stack := ⟨s.reg 2#5 - 112#64,176,80,112⟩

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : Handoff base s u)

theorem order_listed : orderRegion base ∈ constants base s := by
  simp [constants,orderRegion]

theorem stride_listed : strideRegion base ∈ constants base s := by
  simp [constants,strideRegion]

theorem fft_listed {r : Region} (hit : r ∈ fftRegions base) : r ∈ constants base s := by
  simp [constants,hit]

theorem flag_listed : inverseFlag base ∈ constants base s :=
  fft_listed (by simp [fftRegions])

include h in
theorem Handoff.request : Fft.RISCV64.request u 12 true = args base s := by
  unfold Fft.RISCV64.request
  rw [h.dest,h.count,h.roots,h.flag]
  rfl

include h in
theorem Handoff.stack_eq : Fft.RISCV64.layoutAt u = fftFrame s := by
  unfold Fft.RISCV64.layoutAt
  rw [h.stack]
  rfl

theorem fft_partition (s : CPU) :
    (fftFrame s).area = regionSlice (frame s) 224 256 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 112#64 - 256#64,256⟩ : Region) = ⟨s.reg 2#5 - 368#64,256⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem Invocation.fft_inside (p : Addr) (hit : (fftFrame s).area.Contains p) : (frame s).Contains p := by
  rw [fft_partition] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 224+256 ≤ 592;decide) _ hit

theorem Invocation.fft_away (p : Addr) (hit : (saves s).Contains p) :
    ¬(fftFrame s).area.Contains p := by
  rw [fft_partition]
  exact fun q => regionSlices_disjoint (frame s) 224 256 480 112 c.frame_valid
    (by decide) (by change 480+112 ≤ 592;decide) p ⟨q,hit⟩

theorem Invocation.fft_layout : Layout (args base s) (fftFrame s) := by
  have room := c.enoughStack
  have align := c.stackAlign
  refine ⟨⟨by change 1 ≤ 12;decide,by change 4096*32 < 2^64;decide,c.polyValid,c.tableValid,c.poolValid _ order_listed,c.poolValid _ flag_listed,?_⟩,
    ⟨c.polyAligned,c.orderAlign,c.tableAlign,c.flagAlign⟩,⟨?_,by simp [fftFrame]⟩,?_,?_,by simp [fftFrame]⟩
  · rintro p (tab | n | f) hit
    · exact c.tablePoly p ⟨tab,hit⟩
    · exact c.polyFixed p hit (.inr (.inr (.inr ⟨_,order_listed,n⟩)))
    · exact c.polyFixed p hit (.inr (.inr (.inr ⟨_,flag_listed,f⟩)))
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

theorem Handoff.inputs : (args base s).Inputs u.mem := by
  refine ⟨?_,(h.literal c flag_listed rfl).trans c.flagValue,
    canonical_reversal h.buffers.reordered c.canonicalInput,canonical_table h.buffers.roots⟩
  apply (h.literal c order_listed rfl).trans

  exact c.reverseOrder

end Crypto.Kzg.EvalToCoeff.RISCV64
