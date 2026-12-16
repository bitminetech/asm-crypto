import Proofs.KzgInterpolate.X86Constants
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
open Crypto.Baseline (Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulus)

structure FftImage {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : Prop where
  target : canonical (fftBase profile base) = true
  main : loaded (Fft.X86_64.instructions profile.adx) (fftBase profile base) s
  mul : FrMul.X86_64.loaded (transformBase profile base Fft.Image.x86MulDelta) s
  add : loaded FrAdd.x86Instructions (transformBase profile base Fft.Image.x86AddDelta) s
  sub : loaded FrSub.x86Instructions (transformBase profile base Fft.Image.x86SubDelta) s
  mainExec : CodeAuthority (Fft.X86_64.instructions profile.adx) (fftBase profile base) c.authority
  mulExec : CodeAuthority FrMul.x86Instructions (transformBase profile base Fft.Image.x86MulDelta) c.authority
  addExec : CodeAuthority FrAdd.x86Instructions (transformBase profile base Fft.Image.x86AddDelta) c.authority
  subExec : CodeAuthority FrSub.x86Instructions (transformBase profile base Fft.Image.x86SubDelta) c.authority
  aligned : (poolText profile base).base.toNat % 8 = 0
  modulusMatches : FrMul.pack (correctionConstants s (transformBase profile base Fft.Image.x86MulDelta)) = modulus
  inverseMatches : constantWord s (transformBase profile base Fft.Image.x86MulDelta) 32 = BitVec.ofNat 64 negInverse
  targets : ∀ k, canonical (Fft.X86_64.receiver profile.adx (fftBase profile base) k) = true
  resumes : ∀ k, canonical (Fft.X86_64.link (fftBase profile base) k) = true

private theorem text_offset (r : Region) (_valid : r.Valid) (p : Val) (inside : r.Contains p) :
    ∃ i < r.bytes, p = r.base + BitVec.ofNat 64 i := by
  have positions := inside
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes at positions
  let i := p.toNat - r.base.toNat
  have fits : i < r.bytes := by dsimp [i]; omega
  refine ⟨i, fits, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have sum : r.base.toNat + i = p.toNat := by dsimp [i]; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by dsimp [i]; have := p.isLt; omega),
    sum, Nat.mod_eq_of_lt p.isLt]

variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : Handoff profile base s u)

include c h
private theorem move_code {bytes : List (Array UInt8)} {ptr : Val}
    (before : loaded bytes ptr s) (grant : CodeAuthority bytes ptr c.authority)
    (scheduled : ∀ i < byteLength bytes, Fft.X86_64.codeBytes (ctx profile u c.authority)
      (ptr + BitVec.ofNat 64 i)) :
    loaded bytes ptr u ∧ CodeAuthority bytes ptr (fftAuth profile u c.authority) := by
  refine ⟨?_,fun i hi => ⟨(grant.code i hi).1,.inr (.inl (scheduled i hi)),(grant.code i hi).2⟩,
    fun p ex use => h.separate c p use ex.1⟩
  intro i hi
  obtain ⟨r,l,inside⟩ := h.code c _ (scheduled i hi)
  exact (congrArg UInt8.ofBitVec (h.fixed r l _ inside)).trans (before i hi)

variable (im : FftImage c)
include im

theorem Handoff.main_code :
    loaded (Fft.X86_64.instructions profile.adx) (fftBase profile base) u ∧
    CodeAuthority (Fft.X86_64.instructions profile.adx) (fftBase profile base) (fftAuth profile u c.authority) := by
  refine move_code c h im.main im.mainExec ?_
  intro i hi
  refine (.inl ⟨i,hi,?_⟩)
  rw [(h.context (auth := c.authority)).1]

theorem Handoff.rev_code :
    loaded (Crypto.KzgBitReversal.x86Instructions) (reversalBase profile base) u ∧
    CodeAuthority (Crypto.KzgBitReversal.x86Instructions) (reversalBase profile base) (fftAuth profile u c.authority) := by
  refine move_code c h c.reversalCode c.reversalExecute ?_
  intro i hi
  refine (.inr (.inl ⟨i,hi,?_⟩))
  rw [h.rev_eq (auth := c.authority)]

theorem Handoff.mul_code :
    loaded (FrMul.x86Instructions) (transformBase profile base Fft.Image.x86MulDelta) u ∧
    CodeAuthority (FrMul.x86Instructions) (transformBase profile base Fft.Image.x86MulDelta) (fftAuth profile u c.authority) := by
  refine move_code c h im.mul im.mulExec ?_
  intro i hi
  refine (.inr (.inr (.inl ⟨i,hi,?_⟩)))
  rw [h.mul_eq (auth := c.authority)]

theorem Handoff.add_code :
    loaded (FrAdd.x86Instructions) (transformBase profile base Fft.Image.x86AddDelta) u ∧
    CodeAuthority (FrAdd.x86Instructions) (transformBase profile base Fft.Image.x86AddDelta) (fftAuth profile u c.authority) := by
  refine move_code c h im.add im.addExec ?_
  intro i hi
  refine (.inr (.inr (.inr (.inl ⟨i,hi,?_⟩))))
  rw [h.add_eq (auth := c.authority)]

theorem Handoff.sub_code :
    loaded (FrSub.x86Instructions) (transformBase profile base Fft.Image.x86SubDelta) u ∧
    CodeAuthority (FrSub.x86Instructions) (transformBase profile base Fft.Image.x86SubDelta) (fftAuth profile u c.authority) := by
  refine move_code c h im.sub im.subExec ?_
  intro i hi
  refine (.inr (.inr (.inr (.inr ⟨i,hi,?_⟩))))
  rw [h.sub_eq (auth := c.authority)]

theorem Handoff.mul_exec (p : Val) (inside : (Fft.X86_64.mulRegion (ctx profile u c.authority)).Contains p) :
    canonical p = true ∧ (fftAuth profile u c.authority).executable p := by
  obtain ⟨i,hi,rfl⟩ := text_offset _ (h.mul_const c).valid p inside
  rw [Fft.X86_64.mulRegion,h.mul_eq]
  exact (h.mul_code c im).2.code i hi

theorem Handoff.ready : Fft.X86_64.Ready (ctx profile u c.authority) u := by
  refine ⟨h.layout c,h.mul_const c,h.pool_const c,?_,?_,h.mul_exec c im,h.pool_read c,
    ?_,(h.constant_word c 32 (by decide)).trans im.inverseMatches,?_,?_,h.available c,h.writable c,
    h.add_const c,h.sub_const c,?_,?_,?_,?_⟩
  · rw [h.pool_eq];exact im.aligned
  · rw [h.mul_eq];exact (h.mul_code c im).1
  · rw [h.correction c];exact im.modulusMatches
  · rw [(h.context (auth := c.authority)).1];exact (h.main_code c im).1
  · rw [(h.context (auth := c.authority)).1];exact (h.main_code c im).2
  · rw [h.add_eq];exact (h.add_code c im).1
  · rw [h.sub_eq];exact (h.sub_code c im).1
  · rw [h.add_eq];exact (h.add_code c im).2
  · rw [h.sub_eq];exact (h.sub_code c im).2

theorem Handoff.rev : Fft.X86_64.ReversalImage (ctx profile u c.authority) := by
  refine ⟨?_,h.stride_const c,?_,h.stride_value c,h.stride_read c,?_,?_⟩
  · rw [h.rev_eq];exact h.constant c reverse_listed
  · rw [h.stride_eq];exact c.strideAligned
  · rw [h.rev_eq];exact (h.rev_code c im).1
  · rw [h.rev_eq]
    intro p hit
    obtain ⟨i,hi,rfl⟩ := text_offset _ (c.fixedValid _ reverse_listed) p hit
    have len : byteLength Crypto.KzgBitReversal.x86Instructions = 152 := by decide +kernel
    exact (h.rev_code c im).2.code i (by rw [len];exact hi)

omit im in
theorem Handoff.link_ready : Fft.X86_64.Link (ctx profile u c.authority) := by
  have held (i : Nat) (hi : i < 8) :
      (fftScope profile u).shared (u.regs.get .rsp + BitVec.ofNat 64 i) := by
    refine .inr (.inr (.inr (.inr ?_)))
    rw [h.stack,← child_link_base]
    exact caller_region_contains_offset _ (Crypto.HMACSHA256.regionSlice_valid _ _ _ c.frame_valid
      (by change 328 + 8 ≤ 392; decide)) _ hi
  refine ⟨?_,fun i hi => h.can_read c _ (.inl (held i hi)),
    fun i hi use => h.separate c _ use (held i hi)⟩
  change canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
  rw [h.link]
  exact (c.parentExecute.code 85 (by cases profile <;> decide +kernel)).1

theorem Handoff.admission : Fft.X86_64.Admission (ctx profile u c.authority) := by
  refine ⟨h.ready c im,h.live,h.valid_inputs c,h.rev c im,h.link_ready c,⟨?_,?_,?_⟩⟩
  · rw [(h.context (auth := c.authority)).1];exact im.targets
  · rw [(h.context (auth := c.authority)).1];exact im.resumes
  · rw [(h.context (auth := c.authority)).1]
    change canonical (Fft.X86_64.reversalBase profile.adx (fftBase profile base)) = true
    rw [rev_address];exact c.reversal_target

def Handoff.call (c : Invocation profile base s) (h : Handoff profile base s u) (im : FftImage c) :
    Fft.X86_64.Caller (fftBase profile base) :=
  ⟨ctx profile u c.authority,h.pc,h.admission c im,h.separate c,
    ⟨fun _ hit => hit,fun _ hit => hit,fun _ hit => .inl hit.1⟩⟩

end Crypto.Kzg.Interpolate.X86_64
