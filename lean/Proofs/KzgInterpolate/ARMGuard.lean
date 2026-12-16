import Proofs.KzgInterpolate.ARMLayout
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

def fftScope (base : Word) (u : State) := Fft.ARM64.scopeAt (fftBase base) u 6 true

noncomputable def ctx (base : Word) (u : State) : Fft.ARM64.Context :=
  ⟨Fft.ARM64.restrictedCPU (fftScope base u) u,6,true⟩

def mainText (base : Word) : Region := ⟨fftBase base,368⟩
def mulText (base : Word) := FrMul.ARM64.programRegion (transformBase base Fft.Image.arm64MulDelta)
def addText (base : Word) : Region := ⟨transformBase base Fft.Image.arm64AddDelta,96⟩
def subText (base : Word) : Region := ⟨transformBase base Fft.Image.arm64SubDelta,96⟩
def poolText (base : Word) : Region :=
  ⟨transformBase base Fft.Image.arm64MulDelta + BitVec.ofNat 64 FrMul.arm64ModulusOffset,40⟩

variable {base : Word} {s u : State} (c : Invocation base s) (h : Handoff base s u)

theorem main_listed : mainText base ∈ fixedRegions base s :=
  fft_listed (by simp [fftRegions,mainText])

theorem mul_listed : mulText base ∈ fixedRegions base s :=
  fft_listed (by simp [fftRegions,mulText])

theorem add_listed : addText base ∈ fixedRegions base s :=
  fft_listed (by simp [fftRegions,addText])

theorem sub_listed : subText base ∈ fixedRegions base s :=
  fft_listed (by simp [fftRegions,subText])

theorem pool_listed : poolText base ∈ fixedRegions base s :=
  fft_listed (by simp [fftRegions,poolText])

theorem reverse_listed : Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ∈ fixedRegions base s := by
  simp [fixedRegions]

theorem rev_address (base : Word) :
    Fft.ARM64.reversalBase (fftBase base) = reversalBase base := by
  unfold Fft.ARM64.reversalBase fftBase reversalBase
  rw [BitVec.add_comm (BitVec.ofInt 64 arm64FftDelta) base, BitVec.add_comm (BitVec.ofInt 64 arm64ReversalDelta) base]
  rw [BitVec.add_assoc]
  congr 1

theorem stride_address (base : Word) :
    fftBase base + BitVec.ofInt 64 (Fft.Image.arm64StrideDelta) =
      (input base arm64ReversalStrideDelta).base := by
  change BitVec.ofInt 64 arm64FftDelta + base + _ = BitVec.ofInt 64 arm64ReversalStrideDelta + base
  rw [BitVec.add_comm (BitVec.ofInt 64 arm64FftDelta) base, BitVec.add_comm (BitVec.ofInt 64 arm64ReversalStrideDelta) base]
  rw [BitVec.add_assoc]
  congr 1

include h
theorem Handoff.context :
    (ctx base u).base = fftBase base ∧ (ctx base u).req = args base s ∧
    (ctx base u).frame = fftFrame s := by
  exact ⟨h.pc,h.request,h.stack_eq⟩

theorem Handoff.owned (p : Word) :
    (fftScope base u).exclusive p ↔ (fftFrame s).area.Contains p ∨ (poly s).Contains p := by
  change (Fft.ARM64.layoutAt u).area.Contains p ∨ (Fft.ARM64.request u 6 true).state.Contains p ↔ _
  rw [h.stack_eq,h.request]
  rfl

include c
theorem Handoff.use (p : Word) (hit : (fftScope base u).exclusive p) : (scope base s).exclusive p := by
  rcases (h.owned p).mp hit with stack | data
  · exact .inl (c.fft_inside p stack)
  · exact .inr (.inr data)


theorem Handoff.shared (p : Word) (hit : (fftScope base u).shared p) :
    (scope base s).shared p ∨ (table s).Contains p := by
  simp only [fftScope,Fft.ARM64.scopeAt,h.request,Fft.ARM64.mulRegion,Fft.ARM64.addRegion,
    Fft.ARM64.subRegion,Fft.ARM64.pool,Fft.ARM64.poolAt,Fft.ARM64.Context.mul,Fft.ARM64.Context.add,
    Fft.ARM64.Context.sub,Fft.ARM64.Context.base,Fft.ARM64.strideRegion,Fft.ARM64.strideAt,
    h.pc,rev_address,stride_address] at hit
  rcases hit with (tab | n | f) | main | rev | mul | add | sub | stride | pool
  · exact .inr tab
  · exact .inl ⟨_,order_listed,n⟩
  · exact .inl ⟨_,flag_listed,f⟩
  · exact .inl ⟨_,main_listed,main⟩
  · exact .inl ⟨_,reverse_listed,rev⟩
  · exact .inl ⟨_,mul_listed,mul⟩
  · exact .inl ⟨_,add_listed,add⟩
  · exact .inl ⟨_,sub_listed,sub⟩
  · exact .inl ⟨_,stride_listed,stride⟩
  · exact .inl ⟨_,pool_listed,pool⟩

theorem Handoff.protected_subset (p : Word) (hit : (fftScope base u).protected p) : (scope base s).protected p := by
  rcases hit with shared | used
  · rcases h.shared c p shared with keep | tab
    · exact .inl keep
    · exact .inr (.inr (.inl tab))

  · exact .inr (h.use c p used)

theorem Handoff.separate (p : Word) (hit : (fftScope base u).exclusive p) : ¬(fftScope base u).shared p := by
  intro shared
  rcases h.shared c p shared with keep | tab
  · obtain ⟨r,l,q⟩ := keep
    rcases (h.owned p).mp hit with stack | data
    · exact c.stackFixed r l p ⟨c.fft_inside p stack,q⟩
    · exact c.polyFixed r l p ⟨data,q⟩
  · rcases (h.owned p).mp hit with stack | data
    · exact c.stackTable p ⟨c.fft_inside p stack,tab⟩
    · exact c.tablePoly p ⟨tab,data⟩

end Crypto.Kzg.Interpolate.ARM64
