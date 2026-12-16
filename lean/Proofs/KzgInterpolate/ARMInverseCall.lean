import Proofs.KzgInterpolate.ARMInverseLayout
import Proofs.KzgBatchInverse.ARMInversePair
import Proofs.KzgBatchInverse.ARMReturned

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset codeLoaded_of_cells)
open Crypto.Kzg.FrInverse.Qualified.ARM64 (entered entered_pc entered_result entered_exponent literal power)
open Crypto.Kzg.FrPow.ARM64 (baseRegion resultRegion scratchRegion exponentRegion constantsRegion multiplyRegion oneRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (inverseExponent oneWords)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)

def exponent (base : Word) : Region := ⟨literal (invertBase base),32⟩
def powerPC (base : Word) : Word := power (invertBase base)
def invFrame (s : State) := regionSlice (frame s) 176 192

structure InverseImage (base : Word) (s : State) : Prop where
  expAlign : (exponent base).base.toNat % 8 = 0
  constAlign : (constantsRegion (powerPC base)).base.toNat % 8 = 0
  expValue : residue s.mem (exponent base).base = inverseExponent
  one : readLimbs s.mem (oneRegion (powerPC base)).base = oneWords
  constants : readLimbs s.mem (constantsRegion (powerPC base)).base = modulusWords
  inverse : s.mem.read64 ((constantsRegion (powerPC base)).base + 32#64) = BitVec.ofNat 64 negInverse

variable {base : Word} {s u : State} (c : Invocation base s) (h : InverseEntry base s u)
  (b : Basis base s) (im : InverseImage base s)

theorem inverse_suffix : FrInverse.Qualified.ARM64.codeRegion (invertBase base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem exponent_suffix : exponent base ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem power_suffix : FrPow.ARM64.codeRegion (powerPC base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem mul_suffix : multiplyRegion (powerPC base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem constants_suffix : constantsRegion (powerPC base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem one_suffix : oneRegion (powerPC base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

include h
theorem InverseEntry.source : baseRegion (entered u) = shiftInput s := by
  change (⟨u.readReg64 .x0,32⟩ : Region) = _
  rw [h.src]; rfl

theorem InverseEntry.output : resultRegion (entered u) = inverseSlot s := by
  rw [resultRegion,entered_result,h.dst]; rfl

theorem InverseEntry.exponentArea : exponentRegion (entered u) = exponent base := by
  rw [exponentRegion,entered_exponent,h.pc]; rfl

theorem InverseEntry.stackArea : scratchRegion (entered u) = invFrame s := by
  change Crypto.HMACSHA256.stackRegion u.sp 192 = _
  rw [h.stack, invFrame, frame, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 96#64 - 192#64,192⟩ : Region) = ⟨s.sp - 288#64,192⟩
  rw [BitVec.sub_sub]; rfl

theorem InverseEntry.shared {p : Word}
    (hit : (FrPow.ARM64.scope (powerPC base) (entered u)).shared p) : staticRegion base s p := by
  rcases hit with code | mul | constants | one | src | exp
  · exact immutable_hit (suffix_immutable power_suffix) code
  · exact immutable_hit (suffix_immutable mul_suffix) mul
  · exact immutable_hit (suffix_immutable constants_suffix) constants
  · exact immutable_hit (suffix_immutable one_suffix) one
  · rw [h.source] at src
    exact immutable_hit (r := shiftInput s) (by simp [immutable]) src
  · rw [h.exponentArea] at exp
    exact immutable_hit (suffix_immutable exponent_suffix) exp

include c
theorem InverseEntry.stack_inside {p : Word} (hit : (scratchRegion (entered u)).Contains p) :
    (frame s).Contains p := by
  rw [h.stackArea] at hit
  exact regionSlice_inside _ 176 192 c.frame_valid (by change 176+192 ≤ 464;decide) p hit

theorem InverseEntry.stack_away {p : Word} (hit : (savedArea s).Contains p) :
    ¬(scratchRegion (entered u)).Contains p := by
  rw [h.stackArea]
  exact fun q => regionSlices_disjoint (frame s) 176 192 368 96 c.frame_valid
    (by decide) (by change 368+96 ≤ 464;decide) p ⟨q,hit⟩

theorem InverseEntry.alignment :
    (entered u).spAligned = true ∧ ((entered u).sp - 96#64) &&& 15#64 = 0#64 ∧
      ((entered u).readReg64 .lr).toNat % 4 = 0 := by
  change u.spAligned = true ∧ (u.sp - 96#64) &&& 15#64 = 0#64 ∧ (u.readReg64 .lr).toNat % 4 = 0
  rw [State.spAligned,h.stack,h.link]
  have m : base.toNat % 4 = 0 := (Crypto.ARM64.Imported.codeLoaded_iff.mp (c.code .wrapper)).1
  refine ⟨by simp [Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned],?_,?_⟩
  · apply Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask
    have a := c.local_aligned
    have room := c.enoughStack
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ (localStack s).toNat; rw [c.local_width]; omega)]
    change ((localStack s).toNat - 96) % 16 = 0
    omega
  · rw [BitVec.toNat_add]; change ((base.toNat + 100) % 2^64) % 4 = 0; omega

theorem InverseEntry.write (p : Word) (held : (scope base s).protected p)
    (allow : s.mem.canWrite p 1 = true) : u.mem.canWrite p 1 = true := by
  simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.perm p held] using allow

theorem InverseEntry.read_fixed {r : Region} (l : r ∈ fixedRegions base s) :
    ∀ p, r.Contains p → u.mem.canRead p 1 = true :=
  fun p hit => h.read p (.inl ⟨_,l,hit⟩) (c.fixedRead r l p hit)

theorem InverseEntry.inverse_loaded :
    (imageAt base (.invert .inverse)).CodeLoaded u.mem := by
  apply codeLoaded_of_cells (c.code (.invert .inverse))
  intro j fit
  have l := shift_listed (s := s) (inverse_suffix (base := base))
  exact h.cell l _ (caller_region_contains_offset _ (c.fixedValid _ l) j fit)

theorem InverseEntry.power_loaded :
    (imageAt base (.invert (.child .power))).CodeLoaded u.mem := by
  apply codeLoaded_of_cells (c.code (.invert (.child .power)))
  intro j fit
  have l := shift_listed (s := s) (power_suffix (base := base))
  exact h.cell l _ (caller_region_contains_offset _ (c.fixedValid _ l) j fit)

theorem InverseEntry.mul_loaded :
    (imageAt base (.invert (.child .product))).CodeLoaded u.mem := by
  apply codeLoaded_of_cells (c.code (.invert (.child .product)))
  intro j fit
  have l := shift_listed (s := s) (mul_suffix (base := base))
  exact h.cell l _ (caller_region_contains_offset _ (c.fixedValid _ l) j fit)

def InverseEntry.power (c : Invocation base s) (h : InverseEntry base s u)
    (b : Basis base s) (im : InverseImage base s) : FrPow.ARM64.Invocation (powerPC base) where
  cpu := entered u
  ready := h.live
  pc := by rw [entered_pc,h.pc]; rfl
  code := InverseEntry.power_loaded (u := u) c h
  multiply := InverseEntry.mul_loaded (u := u) c h
  stackAvailable := by
    change 192 ≤ u.sp.toNat
    rw [h.stack,c.local_width]
    have := c.enoughStack
    omega
  stackAligned := (h.alignment c).1
  savedAligned := (h.alignment c).2.1
  returnAligned := (h.alignment c).2.2
  inputAligned := by rw [h.source]; exact b.source
  exponentAligned := by rw [h.exponentArea]; exact im.expAlign
  resultAligned := by rw [h.output]; exact b.aligned
  codeValid := c.fixedValid _ (shift_listed power_suffix)
  multiplyValid := c.fixedValid _ (shift_listed mul_suffix)
  constantsValid := c.fixedValid _ (shift_listed constants_suffix)
  constantsAligned := im.constAlign
  oneValid := c.fixedValid _ (shift_listed one_suffix)
  inputValid := by rw [h.source]; exact c.fixedValid _ input_listed
  exponentValid := by rw [h.exponentArea]; exact c.fixedValid _ (shift_listed exponent_suffix)
  resultValid := by rw [h.output]; exact c.fixedValid _ factor_listed
  stackShared := by
    intro p st sh
    obtain ⟨r,l,hit⟩ := static_held (h.shared sh)
    exact c.stackFixed _ l p ⟨h.stack_inside c st,hit⟩
  resultShared := by rw [h.output]; exact fun p hit sh => b.disjoint p hit (h.shared sh)
  stackResult := by rw [h.output]; exact fun p hit => c.stackFixed _ factor_listed p ⟨h.stack_inside c hit.1,hit.2⟩
  readInput := by rw [h.source]; exact h.read_fixed c input_listed
  readExponent := by rw [h.exponentArea]; exact h.read_fixed c (shift_listed exponent_suffix)
  readOne := h.read_fixed c (shift_listed one_suffix)
  readConstants := h.read_fixed c (shift_listed constants_suffix)
  readStack := fun p hit => h.read p (.inr (.inl (h.stack_inside c hit))) (c.stackRead p (h.stack_inside c hit))
  writeStack := fun p hit => h.write c p (.inr (.inl (h.stack_inside c hit))) (c.stackWrite p (h.stack_inside c hit))
  writeResult := by rw [h.output]; exact fun p hit => h.write c p (slot_held hit) (b.write p hit)
  canonical := by
    rw [h.source]
    change (readLimbs u.mem (shiftInput s).base).value < _
    rw [h.block c input_listed (by rfl)]
    exact b.canonical
  oneValue := (h.block c (shift_listed one_suffix) (by rfl)).trans im.one
  constantsValue := (h.block c (shift_listed constants_suffix) (by change 32 ≤ 40;decide)).trans im.constants
  inverseValue := (h.word c (shift_listed constants_suffix) 32 (by change 40 ≤ 40;decide)).trans im.inverse

def InverseEntry.call (c : Invocation base s) (h : InverseEntry base s u)
    (b : Basis base s) (im : InverseImage base s) : FrInverse.Qualified.ARM64.Invocation (invertBase base) where
  cpu := u
  pc := h.pc
  code := h.inverse_loaded c
  codeValid := c.fixedValid _ (shift_listed inverse_suffix)
  child := h.power c b im
  childCPU := rfl
  exponent := by
    change (readLimbs u.mem (exponentRegion (entered u)).base).value = inverseExponent
    rw [h.exponentArea,h.block c (shift_listed exponent_suffix) (by rfl)]
    exact im.expValue
  codeStack := fun p hit => c.stackFixed _ (shift_listed inverse_suffix) p ⟨h.stack_inside c hit.2,hit.1⟩
  codeResult := by
    change (FrInverse.Qualified.ARM64.codeRegion (invertBase base)).Disjoint (resultRegion (entered u))
    rw [h.output]
    exact fun p hit => b.disjoint p hit.2 (immutable_hit (suffix_immutable inverse_suffix) hit.1)

end Crypto.Kzg.Interpolate.ARM64
