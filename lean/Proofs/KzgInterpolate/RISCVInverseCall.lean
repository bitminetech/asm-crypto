import Proofs.KzgInterpolate.RISCVInverseLayout
import Proofs.KzgBatchInverse.RISCVInversePair

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 25000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.Kzg.FrInverse.Qualified.RISCV64 (entered entered_pc entered_source entered_result entered_exponent
  entered_saved entered_mem exponentBase powerBase)
open Crypto.Kzg.FrPow.RISCV64 (sourceArea resultArea totalStack exponentInput modulusArea Routine codeArea linkedOne)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (inverseExponent oneWords)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Keccak256 (byteLength CodeLoaded)
open Crypto.Kzg.FrInverse.Qualified (riscvPrefix)

def exponent (base : Addr) : Region := ⟨exponentBase (invertBase base),32⟩
def powerPC (base : Addr) : Addr := powerBase (invertBase base)
def invFrame (s : CPU) := regionSlice (frame s) 192 288

structure InverseImage (base : Addr) (s : CPU) : Prop where
  expAlign : (exponent base).base.toNat % 8 = 0
  constAlign : (modulusArea (powerPC base)).base.toNat % 8 = 0
  oneAlign : (linkedOne (powerPC base)).base.toNat % 8 = 0
  expValue : residue s.mem (exponent base).base = inverseExponent
  one : readLimbs s.mem (linkedOne (powerPC base)).base = oneWords
  constants : readLimbs s.mem (modulusArea (powerPC base)).base = modulusWords
  inverse : s.mem.read64 ((modulusArea (powerPC base)).base + 32#64) = BitVec.ofNat 64 negInverse
  align : (invertBase base).toNat % 2 = 0
  prefixCode : Crypto.Poly1305.RISCV64.loaded riscvPrefix (invertBase base) s
  prefixPlacement : ChunkCodePlacement riscvPrefix (invertBase base) s.mem
  code : FrPow.RISCV64.LinkedCodeLoaded (powerPC base) s.mem
  codeAlign : ∀ r : Routine, (r.address (powerPC base)).toNat % 2 = 0
  placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address (powerPC base)) s.mem

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : InverseEntry base s u)
  (b : Basis base s) (im : InverseImage base s)

theorem inverse_suffix : FrPow.RISCV64.Inverse.prefixRegion (invertBase base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem exponent_suffix : exponent base ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem constants_suffix : modulusArea (powerPC base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem one_suffix : linkedOne (powerPC base) ∈ suffixRegions base := by
  simp [suffixRegions,exponent,powerPC]

theorem power_suffix (r : Routine) : codeArea (powerPC base) r ∈ suffixRegions base := by
  cases r <;> simp [suffixRegions,powerPC]

include h
theorem InverseEntry.source : sourceArea (entered u) = shiftInput s := by
  rw [sourceArea,show (entered u).reg 10#5 = u.reg 10#5 from entered_source u,h.src]; rfl

theorem InverseEntry.output : resultArea (entered u) = inverseSlot s := by
  rw [resultArea,show (entered u).reg 12#5 = u.reg 11#5 from entered_result u,h.dst]; rfl

theorem InverseEntry.exponentArea : exponentInput (entered u) = exponent base := by
  rw [exponentInput,show (entered u).reg 11#5 = exponentBase u.pc from entered_exponent u,h.pc]; rfl

theorem InverseEntry.stackArea : totalStack (entered u) = invFrame s := by
  rw [totalStack,entered_saved _ _ (by decide) (by decide),h.stack, invFrame, frame, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 112#64 - 288#64,288⟩ : Region) = ⟨s.reg 2#5 - 400#64,288⟩
  rw [BitVec.sub_sub]; rfl

theorem InverseEntry.shared {p : Addr}
    (hit : (FrPow.RISCV64.scope (powerPC base) (entered u)).shared p) : staticRegion base s p := by
  rcases hit with ⟨r,code⟩ | exp | one | constants | src
  · exact immutable_hit (suffix_immutable (power_suffix r)) code
  · rw [h.exponentArea] at exp
    exact immutable_hit (suffix_immutable exponent_suffix) exp
  · exact immutable_hit (suffix_immutable one_suffix) one
  · exact immutable_hit (suffix_immutable constants_suffix) constants
  · rw [h.source] at src
    exact immutable_hit (r := shiftInput s) (by simp [immutable]) src

theorem InverseEntry.slot_away {r : Region} (b : Basis base s) (l : r ∈ immutable base s) :
    (resultArea (entered u)).Disjoint r := by
  rw [h.output]
  exact fun p hit => b.disjoint p hit.1 (immutable_hit l hit.2)

include c
theorem InverseEntry.stack_inside {p : Addr} (hit : (totalStack (entered u)).Contains p) :
    (frame s).Contains p := by
  rw [h.stackArea] at hit
  exact regionSlice_inside _ 192 288 c.frame_valid (by change 192+288 ≤ 592;decide) p hit

theorem InverseEntry.stack_away {p : Addr} (hit : (saves s).Contains p) :
    ¬(totalStack (entered u)).Contains p := by
  rw [h.stackArea]
  exact fun q => regionSlices_disjoint (frame s) 192 288 480 112 c.frame_valid
    (by decide) (by change 480+112 ≤ 592;decide) p ⟨q,hit⟩

theorem InverseEntry.stack_sep {r : Region} (l : r ∈ constants base s) :
    (totalStack (entered u)).Disjoint r :=
  fun p hit => c.stackFixed p (h.stack_inside c hit.1) (.inr (.inr (.inr ⟨_,l,hit.2⟩)))

theorem InverseEntry.alignment :
    288 ≤ ((entered u).reg 2#5).toNat ∧ ((entered u).reg 2#5).toNat % 16 = 0 ∧
      ((entered u).reg 1#5).toNat % 2 = 0 := by
  rw [entered_saved _ 2#5 (by decide) (by decide),entered_saved _ 1#5 (by decide) (by decide),h.link,h.stack]
  have room := c.enoughStack
  have m := c.wrapperAlign
  have a := c.stackAlign
  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat;omega),BitVec.toNat_add]
  change 288 ≤ (s.reg 2#5).toNat - 112 ∧ ((s.reg 2#5).toNat - 112) % 16 = 0 ∧ ((base.toNat + 108) % 2^64) % 2 = 0
  omega

theorem InverseEntry.read_fixed {r : Region} (l : r ∈ constants base s) :
    ∀ p, r.Contains p → (entered u).mem.canRead p 1 = true := by
  rw [entered_mem]
  exact fun p hit => h.read p (.inl (.inr (.inr (.inr ⟨_,l,hit⟩)))) (c.poolRead r l p hit)

theorem InverseEntry.code_cell (r : Routine) (j : Nat) (fit : j < byteLength r.bytes + 2) :
    u.mem.cells (r.address (powerPC base) + BitVec.ofNat 64 j) =
    s.mem.cells (r.address (powerPC base) + BitVec.ofNat 64 j) :=
  h.cell (shift_listed (power_suffix r)) _ (caller_region_contains_offset _
    (c.poolValid _ (shift_listed (power_suffix r))) j fit)

theorem InverseEntry.prefix_cell (j : Nat) (fit : j < byteLength riscvPrefix + 2) :
    u.mem.cells (invertBase base + BitVec.ofNat 64 j) = s.mem.cells (invertBase base + BitVec.ofNat 64 j) :=
  h.cell (shift_listed inverse_suffix) _ (caller_region_contains_offset _
    (c.poolValid _ (shift_listed inverse_suffix)) j fit)

include im
theorem InverseEntry.loaded : FrPow.RISCV64.LinkedCodeLoaded (powerPC base) (entered u).mem := by
  rw [entered_mem]
  constructor
  · intro r j fit
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (h.code_cell c r j (by omega)))).trans (im.code.bytes r j fit)
  · intro r j fit
    have same := h.code_cell c r j (by omega)
    dsimp only
    simp only [Arm64.Memory.perm,same]
    exact im.code.readOnly r j fit

theorem InverseEntry.placement (r : Routine) :
    ChunkCodePlacement r.bytes (r.address (powerPC base)) (entered u).mem := by
  rw [entered_mem]
  exact ⟨(im.placement r).window,(canExec_cells_eq _ _ _ _ (h.code_cell c r)).trans
    (im.placement r).executable,(im.placement r).packed⟩

theorem InverseEntry.prefixPlacement : ChunkCodePlacement riscvPrefix (invertBase base) u.mem :=
  ⟨im.prefixPlacement.window,(canExec_cells_eq _ _ _ _ (h.prefix_cell c)).trans
    im.prefixPlacement.executable,im.prefixPlacement.packed⟩

def InverseEntry.power (c : Invocation base s) (h : InverseEntry base s u)
    (b : Basis base s) (im : InverseImage base s) : FrPow.RISCV64.Invocation (powerPC base) where
  cpu := entered u
  pc := by rw [entered_pc,h.pc]; rfl
  code := h.loaded c im
  codeValid := fun r => c.poolValid _ (shift_listed (power_suffix r))
  exec := fun r => (h.placement c im r).executable
  codeAlignment := im.codeAlign
  stackAvailable := (h.alignment c).1
  stackAligned := (h.alignment c).2.1
  returnAligned := (h.alignment c).2.2
  sourceExtent := by rw [h.source]; exact c.poolValid _ input_listed
  resultExtent := by rw [h.output]; exact c.poolValid _ factor_listed
  sourceAligned := by rw [h.source]; exact b.source
  resultAligned := by rw [h.output]; exact b.aligned
  sourceRead := by rw [h.source]; exact h.read_fixed c input_listed
  resultWrite := by rw [h.output,entered_mem]; exact fun p hit => h.write p (slot_held hit) (b.write p hit)
  stackRead := by rw [entered_mem]; exact fun p hit => h.read p (.inr (.inl (h.stack_inside c hit))) (c.stackRead p (h.stack_inside c hit))
  stackWrite := by rw [entered_mem]; exact fun p hit => h.write p (.inr (.inl (h.stack_inside c hit))) (c.stackWrite p (h.stack_inside c hit))
  stackSource := by rw [h.source]; exact h.stack_sep c input_listed
  stackResult := by rw [h.output]; exact h.stack_sep c factor_listed
  exponentExtent := by rw [h.exponentArea]; exact c.poolValid _ (shift_listed exponent_suffix)
  exponentAligned := by rw [h.exponentArea]; exact im.expAlign
  exponentRead := by rw [h.exponentArea]; exact h.read_fixed c (shift_listed exponent_suffix)
  stackExponent := by rw [h.exponentArea]; exact h.stack_sep c (shift_listed exponent_suffix)
  oneExtent := c.poolValid _ (shift_listed one_suffix)
  oneAligned := im.oneAlign
  oneRead := h.read_fixed c (shift_listed one_suffix)
  oneMatch := by rw [entered_mem]; exact (h.block c (shift_listed one_suffix) (by rfl)).trans im.one
  stackOne := h.stack_sep c (shift_listed one_suffix)
  poolExtent := c.poolValid _ (shift_listed constants_suffix)
  poolAligned := im.constAlign
  poolRead := h.read_fixed c (shift_listed constants_suffix)
  modulusMatch := by rw [entered_mem]; exact (h.block c (shift_listed constants_suffix) (by change 32 ≤ 40;decide)).trans im.constants
  inverseMatch := by rw [entered_mem]; exact (h.word c (shift_listed constants_suffix) 32 (by change 40 ≤ 40;decide)).trans im.inverse
  stackPool := h.stack_sep c (shift_listed constants_suffix)
  canonical := by
    rw [h.source,entered_mem]
    change (readLimbs u.mem (shiftInput s).base).value < _
    rw [h.block c input_listed (by rfl)]
    exact b.canonical
  sourceResult := by
    rw [h.source,h.output]
    exact fun p hit => b.disjoint p hit.2 (immutable_hit (r := shiftInput s) (by simp [immutable]) hit.1)
  exponentResult := by
    rw [h.exponentArea,h.output]
    exact fun p hit => b.disjoint p hit.2 (immutable_hit (suffix_immutable exponent_suffix) hit.1)
  stackCode := fun r => h.stack_sep c (shift_listed (power_suffix r))
  resultCode := fun r => h.slot_away b (suffix_immutable (power_suffix r))
  resultOne := h.slot_away b (suffix_immutable one_suffix)
  resultPool := h.slot_away b (suffix_immutable constants_suffix)

def InverseEntry.call (c : Invocation base s) (h : InverseEntry base s u)
    (b : Basis base s) (im : InverseImage base s) : FrPow.RISCV64.Inverse.Invocation (invertBase base) where
  cpu := u
  pc := h.pc
  code := fun j fit => (congrArg UInt8.ofBitVec (read8_of_cell _ (h.prefix_cell c j (by omega)))).trans (im.prefixCode j fit)
  extent := c.poolValid _ (shift_listed inverse_suffix)
  align := im.align
  child := h.power c b im
  childCPU := rfl
  exponent := by
    change (Crypto.P256.ModAdd.RISCV64.readLimbs (entered u).mem (exponentInput (entered u)).base).value = inverseExponent
    rw [entered_mem,h.exponentArea]
    change (readLimbs u.mem (exponent base).base).value = _
    rw [h.block c (shift_listed exponent_suffix) (by rfl)]
    exact im.expValue
  stackCode := h.stack_sep c (shift_listed inverse_suffix)
  resultCode := h.slot_away b (suffix_immutable inverse_suffix)

end Crypto.Kzg.Interpolate.RISCV64
