import Proofs.KzgInterpolate.X86Layout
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
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

def Profile.adx : Profile → Bool
  | .baseline => false
  | .sha => true

def fftScope (profile : Profile) (u : Cpu) : BorrowScope :=
  Fft.X86_64.Context.scope ⟨u,profile.adx,⟨fun _ => False,fun _ => False,fun _ => False⟩,6,true⟩

def fftAuth (profile : Profile) (u : Cpu) (auth : Authority) : Authority where
  readable := (fftScope profile u).protected
  writable := (fftScope profile u).exclusive
  executable p := (fftScope profile u).shared p ∧ auth.executable p

def ctx (profile : Profile) (u : Cpu) (auth : Authority) : Fft.X86_64.Context :=
  ⟨u,profile.adx,fftAuth profile u auth,6,true⟩

def mainText (profile : Profile) (base : Val) : Region := ⟨fftBase profile base,459⟩
def mulText (profile : Profile) (base : Val) := FrMul.X86_64.codeRegion (transformBase profile base Fft.Image.x86MulDelta)
def addText (profile : Profile) (base : Val) : Region := ⟨transformBase profile base Fft.Image.x86AddDelta,104⟩
def subText (profile : Profile) (base : Val) : Region := ⟨transformBase profile base Fft.Image.x86SubDelta,100⟩
def poolText (profile : Profile) (base : Val) : Region :=
  ⟨transformBase profile base Fft.Image.x86MulDelta + BitVec.ofNat 64 FrMul.x86ModulusOffset,40⟩

variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : Handoff profile base s u)

theorem main_listed : mainText profile base ∈ fixedRegions profile base s :=
  fft_listed (by simp [fftRegions,mainText])

theorem mul_listed : mulText profile base ∈ fixedRegions profile base s :=
  fft_listed (by simp [fftRegions,mulText])

theorem add_listed : addText profile base ∈ fixedRegions profile base s :=
  fft_listed (by simp [fftRegions,addText])

theorem sub_listed : subText profile base ∈ fixedRegions profile base s :=
  fft_listed (by simp [fftRegions,subText])

theorem pool_listed : poolText profile base ∈ fixedRegions profile base s :=
  fft_listed (by simp [fftRegions,poolText])

theorem reverse_listed : Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base) ∈ fixedRegions profile base s := by
  simp [fixedRegions]

theorem rev_address (profile : Profile) (base : Val) :
    Fft.X86_64.reversalBase profile.adx (fftBase profile base) = reversalBase profile base := by
  unfold Fft.X86_64.reversalBase fftBase reversalBase inputAddress
  rw [BitVec.add_assoc]
  congr 1
  cases profile <;> decide +kernel

theorem stride_address (profile : Profile) (base : Val) :
    fftBase profile base + BitVec.ofInt 64 (Fft.X86_64.strideDelta profile.adx) =
      (strideRegion profile base).base := by
  change base + BitVec.ofInt 64 profile.fftDelta + _ = base + BitVec.ofInt 64 profile.reversalStrideDelta
  rw [BitVec.add_assoc]
  congr 1
  cases profile <;> decide +kernel

include h
theorem Handoff.context {auth : Authority} :
    (ctx profile u auth).base = fftBase profile base ∧ (ctx profile u auth).req = args profile base s ∧
    (ctx profile u auth).frame = fftFrame s := by
  exact ⟨h.pc,h.request,h.stack_eq⟩

theorem Handoff.owned (p : Val) :
    (fftScope profile u).exclusive p ↔ (fftFrame s).area.Contains p ∨ (poly s).Contains p := by
  change (Fft.X86_64.layoutAt u).area.Contains p ∨ (Fft.X86_64.request u 6 true).state.Contains p ↔ _
  rw [h.stack_eq,h.request]
  rfl

include c
theorem Handoff.use (p : Val) (hit : (fftScope profile u).exclusive p) : (scope profile base s).exclusive p := by
  rcases (h.owned p).mp hit with stack | data
  · exact .inl (c.fft_inside p stack)
  · exact .inr (.inr data)

theorem Handoff.code {auth : Authority} (p : Val) (hit : Fft.X86_64.codeBytes (ctx profile u auth) p) :
    (scope profile base s).shared p := by
  have pc := h.pc
  simp only [Fft.X86_64.codeBytes,ctx,Fft.X86_64.Context.base,Fft.X86_64.revAt, Fft.X86_64.Context.mul,
    Fft.X86_64.Context.add,Fft.X86_64.Context.sub,pc,rev_address] at hit
  rcases hit with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · have l : mainText profile base ∈ fixedRegions profile base s := main_listed
    have len : byteLength (Fft.X86_64.instructions profile.adx) = 459 := by cases profile <;> decide +kernel
    rw [len] at hj
    refine ⟨_,l,?_⟩
    exact caller_region_contains_offset _ (c.fixedValid _ l) _ hj
  · have l : Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base) ∈ fixedRegions profile base s := reverse_listed
    have len : byteLength (Crypto.KzgBitReversal.x86Instructions) = 152 := by decide +kernel
    rw [len] at hj
    refine ⟨_,l,?_⟩
    exact caller_region_contains_offset _ (c.fixedValid _ l) _ hj
  · have l : mulText profile base ∈ fixedRegions profile base s := mul_listed
    refine ⟨_,l,?_⟩
    cases profile <;> exact caller_region_contains_offset _ (c.fixedValid _ l) _ hj
  · have l : addText profile base ∈ fixedRegions profile base s := add_listed
    have len : byteLength (FrAdd.x86Instructions) = 104 := by decide +kernel
    rw [len] at hj
    refine ⟨_,l,?_⟩
    cases profile <;> exact caller_region_contains_offset _ (c.fixedValid _ l) _ hj
  · have l : subText profile base ∈ fixedRegions profile base s := sub_listed
    have len : byteLength (FrSub.x86Instructions) = 100 := by decide +kernel
    rw [len] at hj
    refine ⟨_,l,?_⟩
    cases profile <;> exact caller_region_contains_offset _ (c.fixedValid _ l) _ hj

theorem Handoff.shared (p : Val) (hit : (fftScope profile u).shared p) :
    (scope profile base s).shared p ∨ (table s).Contains p ∨ (childLink s).Contains p := by
  change (ctx profile u c.authority).scope.shared p at hit
  rcases hit with request | code | stride | pool | link
  · change (Fft.X86_64.request u 6 true).shared p at request
    rw [h.request] at request
    rcases request with tab | n | f
    · exact .inr (.inl tab)
    · exact .inl ⟨_,order_listed,n⟩
    · exact .inl ⟨_,flag_listed,f⟩
  · exact .inl (h.code c _ code)
  · change (⟨u.rip + BitVec.ofInt 64 (Fft.X86_64.strideDelta profile.adx),8⟩ : Region).Contains p at stride
    rw [h.pc,stride_address] at stride
    exact .inl ⟨_,stride_listed,stride⟩
  · change (⟨Fft.X86_64.receiver profile.adx u.rip .scale + BitVec.ofNat 64 FrMul.x86ModulusOffset,40⟩ : Region).Contains p at pool
    rw [h.pc] at pool
    refine .inl ⟨_,pool_listed,?_⟩
    cases profile <;> exact pool
  · change (⟨u.regs.get .rsp,8⟩ : Region).Contains p at link
    rw [h.stack,← child_link_base] at link
    exact .inr (.inr link)

theorem Handoff.protected_subset (p : Val) (hit : (fftScope profile u).protected p) : (scope profile base s).protected p := by
  rcases hit with shared | used
  · rcases h.shared c p shared with keep | tab | link
    · exact .inl keep
    · exact .inr (.inr (.inl tab))
    · exact .inr (.inl (c.link_in_frame p link))
  · exact .inr (h.use c p used)

theorem Handoff.separate (p : Val) (hit : (fftScope profile u).exclusive p) : ¬(fftScope profile u).shared p := by
  intro shared
  rcases h.shared c p shared with keep | tab | link
  · obtain ⟨r,l,q⟩ := keep
    rcases (h.owned p).mp hit with stack | data
    · exact c.frameFixed r l p ⟨c.fft_inside p stack,q⟩
    · exact c.polyFixed r l p ⟨data,q⟩
  · rcases (h.owned p).mp hit with stack | data
    · exact c.frameTable p ⟨c.fft_inside p stack,tab⟩
    · exact c.tablePoly p ⟨tab,data⟩
  · rcases (h.owned p).mp hit with stack | data
    · rw [fft_partition] at stack
      exact regionSlices_disjoint (frame s) 120 208 328 8 c.frame_valid (by decide)
        (by change 328 + 8 ≤ 392;decide) p ⟨stack,link⟩
    · exact c.stackPoly p ⟨c.link_in_frame p link,data⟩

end Crypto.Kzg.Interpolate.X86_64
