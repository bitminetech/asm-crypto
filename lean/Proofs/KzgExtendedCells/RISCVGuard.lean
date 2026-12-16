import Proofs.KzgExtendedCells.RISCVLayout
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

def fftScope (u : CPU) := Fft.RISCV64.sc u 13 false

noncomputable def ctx (u : CPU) : Fft.RISCV64.Context :=
  ⟨Fft.RISCV64.restrictedCPU (fftScope u) u,13,false⟩

def mainText (base : Addr) : Region := ⟨fftBase base,340⟩
def mulText (base : Addr) := FrMul.RISCV64.codeRegion (transformBase base Fft.Image.riscvMulDelta)
def addText (base : Addr) : Region := ⟨transformBase base Fft.Image.riscvAddDelta,byteLength FrAdd.riscvInstructions + 2⟩
def subText (base : Addr) : Region := ⟨transformBase base Fft.Image.riscvSubDelta,byteLength FrSub.riscvInstructions + 2⟩
def poolText (base : Addr) : Region :=
  ⟨transformBase base Fft.Image.riscvMulDelta + BitVec.ofNat 64 FrMul.riscvModulusOffset,40⟩

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : Handoff base s u)

theorem main_listed : mainText base ∈ constants base s :=
  fft_listed (by simp [fftRegions,mainText])

theorem mul_listed : mulText base ∈ constants base s :=
  fft_listed (by simp [fftRegions,mulText])

theorem add_listed : addText base ∈ constants base s :=
  fft_listed (by simp [fftRegions,addText])

theorem sub_listed : subText base ∈ constants base s :=
  fft_listed (by simp [fftRegions,subText])

theorem pool_listed : poolText base ∈ constants base s :=
  fft_listed (by simp [fftRegions,poolText])

theorem rev_address (base : Addr) :
    Fft.RISCV64.reversalBase (fftBase base) = reversalBase base := by
  unfold Fft.RISCV64.reversalBase fftBase reversalBase inputAddress
  rw [BitVec.add_assoc]
  congr 1

theorem stride_address (base : Addr) :
    fftBase base + BitVec.ofInt 64 (Fft.Image.riscvStrideDelta) =
      (strideRegion base).base := by
  change base + BitVec.ofInt 64 riscvFftDelta + _ = base + BitVec.ofInt 64 riscvReversalStrideDelta
  rw [BitVec.add_assoc]
  congr 1

include h
theorem Handoff.context :
    (ctx u).base = fftBase base ∧ (ctx u).req = args base s ∧
    (ctx u).frame = fftFrame s := by
  exact ⟨h.pc,h.request,h.stack_eq⟩

theorem Handoff.owned (p : Addr) :
    (fftScope u).exclusive p ↔ (fftFrame s).area.Contains p ∨ (poly s).Contains p := by
  change (Fft.RISCV64.layoutAt u).area.Contains p ∨ (Fft.RISCV64.request u 13 false).state.Contains p ↔ _
  rw [h.stack_eq,h.request]
  rfl

include c
theorem Handoff.use (p : Addr) (hit : (fftScope u).exclusive p) : (scope base s).exclusive p := by
  rcases (h.owned p).mp hit with stack | data
  · exact .inl (c.fft_inside p stack)
  · exact .inr (.inr (.inl data))


theorem Handoff.code (p : Addr) (hit : Fft.RISCV64.codeBytes u p) : fixedRegion base s p := by
  obtain ⟨r,j,fit,rfl⟩ := hit
  rw [h.pc] at *
  cases r with
  | reversal =>
    change (byteLength Crypto.KzgBitReversal.riscvInstructions + 2) > j at fit
    change fixedRegion base s (Fft.RISCV64.reversalBase (fftBase base) + _)
    rw [rev_address]
    exact .inr (.inl (caller_region_contains_offset _ c.reversalValid j fit))
  | main =>
    have l : mainText base ∈ constants base s := main_listed
    refine .inr (.inr (.inr ⟨_,l,caller_region_contains_offset _ (c.poolValid _ l) j ?_⟩))
    change j < byteLength Fft.Image.riscvInstructions + 2 at fit
    rw [show byteLength Fft.Image.riscvInstructions + 2 = 340 by decide +kernel] at fit
    exact fit
  | mul =>
    have l : mulText base ∈ constants base s := mul_listed
    refine .inr (.inr (.inr ⟨_,l,caller_region_contains_offset _ (c.poolValid _ l) j ?_⟩))
    exact fit
  | add =>
    have l : addText base ∈ constants base s := add_listed
    refine .inr (.inr (.inr ⟨_,l,caller_region_contains_offset _ (c.poolValid _ l) j ?_⟩))
    exact fit
  | sub =>
    have l : subText base ∈ constants base s := sub_listed
    refine .inr (.inr (.inr ⟨_,l,caller_region_contains_offset _ (c.poolValid _ l) j ?_⟩))
    exact fit

theorem Handoff.shared (p : Addr) (hit : (fftScope u).shared p) :
    (scope base s).shared p ∨ (table s).Contains p := by
  simp only [fftScope,Fft.RISCV64.sc,h.request,Fft.RISCV64.pool,Fft.RISCV64.poolAt,
    Fft.RISCV64.Context.mul,Fft.RISCV64.Context.base,Fft.RISCV64.strideRegion,Fft.RISCV64.strideAt,
    h.pc,stride_address] at hit
  rcases hit with code | (tab | n | f) | stride | pool
  · exact .inl (h.code c _ code)
  · exact .inr tab
  · exact .inl (.inr (.inr (.inr ⟨_,order_listed,n⟩)))
  · exact .inl (.inr (.inr (.inr ⟨_,flag_listed,f⟩)))
  · exact .inl (.inr (.inr (.inr ⟨_,stride_listed,stride⟩)))
  · exact .inl (.inr (.inr (.inr ⟨_,pool_listed,pool⟩)))

theorem Handoff.protected_subset (p : Addr) (hit : (fftScope u).protected p) : (scope base s).protected p := by
  rcases hit with shared | used
  · rcases h.shared c p shared with keep | tab
    · exact .inl keep
    · exact .inr (.inr (.inl tab))

  · exact .inr (h.use c p used)

theorem Handoff.separate (p : Addr) (hit : (fftScope u).exclusive p) : ¬(fftScope u).shared p := by
  intro shared
  rcases h.shared c p shared with keep | tab
  · rcases (h.owned p).mp hit with stack | data
    · exact c.stackFixed p (c.fft_inside p stack) keep
    · exact c.polyFixed p data keep
  · rcases (h.owned p).mp hit with stack | data
    · exact c.stackTable p ⟨c.fft_inside p stack,tab⟩
    · exact c.tablePoly p ⟨tab,data⟩

end Crypto.Kzg.ExtendedCells.RISCV64
