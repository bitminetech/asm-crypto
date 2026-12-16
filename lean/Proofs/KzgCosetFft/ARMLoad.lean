import Proofs.KzgCosetFft.ARMConstants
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
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.ARM64.Imported (codeLoaded_of_cells)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure FftImage (base : Word) (s : State) : Prop where
  programs : ∀ part, (Fft.ARM64.imageAt (fftBase base) part).CodeLoaded s.mem
  poolAligned : (poolText base).base.toNat % 8 = 0
  modulusMatches : readLimbs s.mem (poolText base).base = modulusWords
  inverseMatches : s.mem.read64 ((poolText base).base + 32#64) = BitVec.ofNat 64 negInverse

variable {base : Word} {s u : State} (c : Invocation base s) (h : Handoff base s u)

include c h
private theorem code {program : Arm64.Program} {r : Region} (listed : r ∈ fixedRegions base s)
    (same : r.base = program.base) (width : program.code.length = r.bytes)
    (loaded : program.CodeLoaded s.mem)
    (held : ∀ p, r.Contains p → (fftScope base s u).shared p) :
    program.CodeLoaded (ctx base s u).entry.mem := by
  have inside (i : Nat) (hi : i < program.code.length) :
      r.Contains (program.base + BitVec.ofNat 64 i) := by
    rw [← same]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (width ▸ hi)
  exact code_view (codeLoaded_of_cells loaded (fun i hi => h.fixed _ listed _ (inside i hi)))
    (fun i hi => .inl (held _ (inside i hi)))

variable (im : FftImage base s)
include im

theorem Handoff.main_code : (Fft.ARM64.wrapper (ctx base s u).base).CodeLoaded (ctx base s u).entry.mem := by
  rw [h.context.1]
  refine code c h main_listed rfl ?_ (im.programs .main) ?_
  · change (Fft.ARM64.imageAt (fftBase base) .main).code.length = _
    simp only [Fft.ARM64.imageAt,Fft.ARM64.wrapper,mainText]
    rfl
  · intro p hit
    exact (.inr (.inl hit))

theorem Handoff.reverse_code : (Crypto.KzgBitReversal.ARM64.image (Fft.ARM64.revAt (ctx base s u))).CodeLoaded (ctx base s u).entry.mem := by
  rw [h.rev_eq]
  refine code c h reverse_listed rfl ?_ (c.code (.transform .reversal)) ?_
  · rfl
  · intro p hit
    apply show _ → (fftScope base s u).shared p from fun q => (.inr (.inr (.inl q)))
    rw [rev_address]; exact hit

theorem Handoff.mul_code : (FrMul.ARM64.program (ctx base s u).mul).CodeLoaded (ctx base s u).entry.mem := by
  rw [h.mul_eq]
  refine code c h mul_listed rfl ?_ (im.programs .mul) ?_
  · change (Fft.ARM64.imageAt (fftBase base) .mul).code.length = _
    rfl
  · intro p hit
    apply show _ → (fftScope base s u).shared p from fun q => (.inr (.inr (.inr (.inl q))))
    simp only [Fft.ARM64.mulRegion,Fft.ARM64.Context.mul,Fft.ARM64.Context.base,h.pc]
    exact hit

theorem Handoff.add_code : (FrAdd.ARM64.program (ctx base s u).add).CodeLoaded (ctx base s u).entry.mem := by
  rw [h.add_eq]
  refine code c h add_listed rfl ?_ (im.programs .add) ?_
  · change (Fft.ARM64.imageAt (fftBase base) .add).code.length = _
    rfl
  · intro p hit
    apply show _ → (fftScope base s u).shared p from fun q => (.inr (.inr (.inr (.inr (.inl q)))))
    simp only [Fft.ARM64.addRegion,Fft.ARM64.Context.add,Fft.ARM64.Context.base,h.pc]
    exact hit

theorem Handoff.sub_code : (FrSub.ARM64.program (ctx base s u).sub).CodeLoaded (ctx base s u).entry.mem := by
  rw [h.sub_eq]
  refine code c h sub_listed rfl ?_ (im.programs .sub) ?_
  · change (Fft.ARM64.imageAt (fftBase base) .sub).code.length = _
    rfl
  · intro p hit
    apply show _ → (fftScope base s u).shared p from fun q => (.inr (.inr (.inr (.inr (.inr (.inl q))))))
    simp only [Fft.ARM64.subRegion,Fft.ARM64.Context.sub,Fft.ARM64.Context.base,h.pc]
    exact hit

theorem Handoff.ready : Fft.ARM64.Ready (ctx base s u) (ctx base s u).entry := by
  refine ⟨h.layout c,h.mul_const c,h.pool_const c,?_,h.mul_code c im,h.pool_read c,
    (h.pool_limbs c).trans im.modulusMatches,(h.inverse_word c).trans im.inverseMatches,?_,
    h.main_code c im,h.available c,h.writable c,h.add_const c,h.sub_const c,
    h.add_code c im,h.sub_code c im⟩
  · rw [h.pool_eq];exact im.poolAligned
  · rw [h.context.1]
    exact (Crypto.ARM64.Imported.codeLoaded_iff.mp (im.programs .main)).1

theorem Handoff.admission : Fft.ARM64.Admission (ctx base s u) := by
  refine ⟨h.ready c im,h.live,h.valid_inputs c,
    ⟨?_,h.stride_const c,?_,h.stride_value c,h.stride_read c,h.reverse_code c im⟩,⟨?_⟩⟩
  · rw [h.rev_eq];exact h.constant c reverse_listed
  · rw [h.stride_eq];exact c.reversalStrideAlignment
  · change u.spAligned = true
    simp [State.spAligned,h.stack,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned]

def Handoff.call (c : Invocation base s) (h : Handoff base s u) (im : FftImage base s) : Fft.ARM64.Call (fftBase base) :=
  ⟨u,degree s,backward s,h.pc,h.separate c,h.admission c im⟩

end Crypto.Kzg.CosetFft.ARM64
