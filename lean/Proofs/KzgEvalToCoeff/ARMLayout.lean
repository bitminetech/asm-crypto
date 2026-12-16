import Proofs.KzgEvalToCoeff.ARMHandoff
import Proofs.KzgFft.ARMEqual
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.EvalToCoeff.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)

def args (base : Word) (s : State) : Request :=
  ⟨s.readReg64 .x0,(input base arm64ReversalOrderDelta).base,s.readReg64 .x1,(inverseFlag base).base,12,true⟩

def fftFrame (s : State) : Stack := ⟨localStack s,160,0,96⟩

variable {base : Word} {s u : State} (c : Invocation base s) (h : Handoff base s u)

theorem order_listed : input base arm64ReversalOrderDelta ∈ fixedRegions base s := by
  simp [fixedRegions]

theorem stride_listed : input base arm64ReversalStrideDelta ∈ fixedRegions base s := by
  simp [fixedRegions]

theorem fft_listed {r : Region} (hit : r ∈ fftRegions base) : r ∈ fixedRegions base s := by
  simp [fixedRegions,hit]

theorem flag_listed : inverseFlag base ∈ fixedRegions base s :=
  fft_listed (by simp [fftRegions])

include h in
theorem Handoff.request : Fft.ARM64.request u 12 true = args base s := by
  unfold Fft.ARM64.request
  rw [h.dest,h.count,h.roots,h.flag]
  rfl

include h in
theorem Handoff.stack_eq : Fft.ARM64.layoutAt u = fftFrame s := by
  unfold Fft.ARM64.layoutAt
  rw [h.stack]
  rfl

theorem fft_partition (s : State) :
    (fftFrame s).area = regionSlice (frame s) 208 160 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 96#64 - 160#64,160⟩ : Region) = ⟨s.sp - 256#64,160⟩
  rw [BitVec.sub_sub]
  rfl

include c
theorem Invocation.fft_inside (p : Word) (hit : (fftFrame s).area.Contains p) : (frame s).Contains p := by
  rw [fft_partition] at hit
  exact regionSlice_inside _ _ _ c.frame_valid (by change 208+160 ≤ 464;decide) _ hit

theorem Invocation.fft_away (p : Word) (hit : (savedArea s).Contains p) :
    ¬(fftFrame s).area.Contains p := by
  rw [fft_partition]
  exact fun q => regionSlices_disjoint (frame s) 208 160 368 96 c.frame_valid
    (by decide) (by change 368+96 ≤ 464;decide) p ⟨q,hit⟩

theorem Invocation.fft_layout : Layout (args base s) (fftFrame s) := by
  have room := c.enoughStack
  have align := c.stackAlign
  refine ⟨⟨by change 1 ≤ 12;decide,by change 4096*32 < 2^64;decide,c.polyValid,c.tableValid,c.fixedValid _ order_listed,c.fixedValid _ flag_listed,?_⟩,
    ⟨c.polyAligned,c.reversalOrderAlignment,c.tableAlign,c.flagAlign⟩,⟨?_,by simp [fftFrame]⟩,?_,?_,by simp [fftFrame]⟩
  · rintro p (tab | n | f) hit
    · exact c.tablePoly p ⟨tab,hit⟩
    · exact c.polyFixed _ order_listed p ⟨hit,n⟩
    · exact c.polyFixed _ flag_listed p ⟨hit,f⟩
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

include h
theorem Handoff.literal {r : Region} (l : r ∈ fixedRegions base s) (sz : r.bytes = 8) :
    u.mem.read64 r.base = s.mem.read64 r.base := by
  apply read64_eq_of_cells
  intro j
  have inside := caller_region_contains_offset _ (c.fixedValid _ l) j.val (by rw [sz]; exact j.isLt)
  exact h.fixed _ l _ inside

theorem Handoff.inputs : (args base s).Inputs u.mem := by
  refine ⟨?_,(h.literal c flag_listed rfl).trans c.flagValue,
    canonical_reversal h.buffers.reordered c.canonicalInput,canonical_table h.buffers.roots⟩
  apply (h.literal c order_listed rfl).trans

  exact c.reversalOrder

end Crypto.Kzg.EvalToCoeff.ARM64
