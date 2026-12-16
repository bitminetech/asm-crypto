import Proofs.KzgInterpolate.X86InverseLayout
import Proofs.KzgBatchInverse.X86InversePair
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace Crypto.Kzg.Interpolate.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrPow.X86_64.Inverse (entered located moved exponentBase powerBase)
open Crypto.Kzg.FrPow.X86_64 (inputArea outputArea totalStack exponentInput Wrapper linkedOne linkedReturn
  multiplyArea multiplyAddress mulInstructions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (inverseExponent oneWords)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrMul.X86_64 (poolRegion correctionConstants constantWord)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrInverse.Qualified (x86Prefix)

def exponent (p : Profile) (base : Val) : Region := ⟨exponentBase (invertBase p base),32⟩
def powerPC (p : Profile) (base : Val) := powerBase (invertBase p base)
def invFrame (s : Cpu) := regionSlice (frame s) 128 200
def forward (p : Profile) (base : Val) (u : Cpu) := entered (invertBase p base) u
def fullAuthority {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : Authority :=
  {c.authority with writable := fun p => c.authority.writable p ∨ (inverseSlot s).Contains p}

structure InverseImage {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : Prop where
  expValue : residue (byteView s.mem) (exponent profile base).base = inverseExponent
  one : readLimbs (byteView s.mem) (linkedOne (powerPC profile base)).base = oneWords
  constants : FrMul.pack (correctionConstants s (multiplyAddress (powerPC profile base))) = modulus
  inverse : constantWord s (multiplyAddress (powerPC profile base)) 32 = BitVec.ofNat 64 negInverse
  prefixCode : loaded x86Prefix (invertBase profile base) s
  prefixGrant : CodeAuthority x86Prefix (invertBase profile base) c.authority
  code : ∀ w : Wrapper, loaded w.bytes (w.address (powerPC profile base)) s
  grant : ∀ w : Wrapper, CodeAuthority w.bytes (w.address (powerPC profile base)) c.authority
  product : FrMul.X86_64.loaded (multiplyAddress (powerPC profile base)) s
  productGrant : CodeAuthority mulInstructions (multiplyAddress (powerPC profile base)) c.authority

section
variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s)
  (h : InverseEntry profile base s u) (b : Basis profile base s) (im : InverseImage c)

theorem inverse_suffix : FrPow.X86_64.Inverse.codeArea (invertBase profile base) ∈ suffixRegions profile base := by
  simp [suffixRegions,exponent,powerPC]

theorem exponent_suffix : exponent profile base ∈ suffixRegions profile base := by
  simp [suffixRegions,exponent,powerPC]

theorem constants_suffix : poolRegion (multiplyAddress (powerPC profile base)) ∈ suffixRegions profile base := by
  simp [suffixRegions,exponent,powerPC]

theorem one_suffix : linkedOne (powerPC profile base) ∈ suffixRegions profile base := by
  simp [suffixRegions,exponent,powerPC]

theorem product_suffix : multiplyArea (powerPC profile base) ∈ suffixRegions profile base := by
  simp [suffixRegions,exponent,powerPC]

theorem power_suffix (w : Wrapper) : FrPow.X86_64.codeArea w (powerPC profile base) ∈ suffixRegions profile base := by
  cases w <;> simp [suffixRegions,powerPC]

theorem forward_stack (p : Profile) (base : Val) (u : Cpu) :
    (forward p base u).regs.get .rsp = u.regs.get .rsp := by
  simp (config := {decide := true}) only [forward,entered,located,moved,Regs.get_set_ne]

theorem forward_exponent (p : Profile) (base : Val) (u : Cpu) :
    exponentInput (forward p base u) = exponent p base := by
  simp only [exponentInput,forward,entered,located,Regs.get_set_same,exponent]

include h
theorem InverseEntry.source : inputArea (forward profile base u) = shiftInput s := by
  simp (config := {decide := true}) only [inputArea,forward,entered,located,moved,Regs.get_set_ne,h.src]
  rfl

theorem InverseEntry.output : outputArea (forward profile base u) = inverseSlot s := by
  simp (config := {decide := true}) only [outputArea,forward,entered,located,moved,Regs.get_set_ne,Regs.get_set_same,h.dst]
  rfl

theorem InverseEntry.linkArea : linkedReturn (forward profile base u) = childLink s := by
  rw [linkedReturn,forward_stack,h.stack,← child_link_base]
  rfl

theorem InverseEntry.stackArea : totalStack (forward profile base u) = invFrame s := by
  rw [totalStack,forward_stack,h.stack,invFrame,frame,stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.regs.get .rsp - 64#64 - 200#64,200⟩ : Region) = ⟨s.regs.get .rsp - 264#64,200⟩
  rw [BitVec.sub_sub]; rfl

theorem InverseEntry.shared {p : Val}
    (hit : (FrPow.X86_64.scope (powerPC profile base) (forward profile base u)).shared p) :
    staticRegion profile base s p ∨ (childLink s).Contains p := by
  rcases hit with ⟨w,code⟩ | mul | link | one | exp | constants | src
  · exact .inl (immutable_hit (suffix_immutable (power_suffix w)) code)
  · exact .inl (immutable_hit (suffix_immutable product_suffix) mul)
  · rw [h.linkArea] at link; exact .inr link
  · exact .inl (immutable_hit (suffix_immutable one_suffix) one)
  · rw [forward_exponent] at exp; exact .inl (immutable_hit (suffix_immutable exponent_suffix) exp)
  · exact .inl (immutable_hit (suffix_immutable constants_suffix) constants)
  · rw [h.source] at src
    exact .inl (immutable_hit (r := shiftInput s) (by simp [immutable]) src)

include c
theorem InverseEntry.stack_inside {p : Val} (hit : (totalStack (forward profile base u)).Contains p) :
    (frame s).Contains p := by
  rw [h.stackArea] at hit
  exact regionSlice_inside _ 128 200 c.frame_valid (by change 128+200 ≤ 392;decide) p hit

theorem InverseEntry.stack_away {p : Val} (hit : (outerSaves s).Contains p) :
    ¬(totalStack (forward profile base u)).Contains p := by
  rw [h.stackArea]
  exact fun q => regionSlices_disjoint (frame s) 128 200 344 48 c.frame_valid
    (by decide) (by change 344+48 ≤ 392;decide) p ⟨q,hit⟩

theorem InverseEntry.stack_sep {r : Region} (l : r ∈ fixedRegions profile base s) :
    (totalStack (forward profile base u)).Disjoint r :=
  fun p hit => c.frameFixed _ l p ⟨h.stack_inside c hit.1,hit.2⟩

theorem InverseEntry.link_sep : (totalStack (forward profile base u)).Disjoint (childLink s) := by
  rw [h.stackArea]
  exact regionSlices_disjoint (frame s) 128 200 328 8 c.frame_valid
    (by decide) (by change 328+8 ≤ 392;decide)

theorem InverseEntry.alignment :
    200 ≤ ((forward profile base u).regs.get .rsp).toNat ∧
    ((forward profile base u).regs.get .rsp).toNat % 16 = 8 := by
  rw [forward_stack,h.stack]
  have a := c.stackSpace
  have b := c.align
  unfold childStack
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ (s.regs.get .rsp).toNat;omega)]
  change 200 ≤ (s.regs.get .rsp).toNat - 64 ∧ ((s.regs.get .rsp).toNat - 64) % 16 = 8
  omega

theorem InverseEntry.partition (b : Basis profile base s) (p : Val)
    (ex : (FrPow.X86_64.scope (powerPC profile base) (forward profile base u)).exclusive p)
    (sh : (FrPow.X86_64.scope (powerPC profile base) (forward profile base u)).shared p) : False := by
  rcases ex with stack | slot
  · rcases h.shared sh with ⟨r,l,t⟩ | link
    · exact h.stack_sep c (immutable_list l) p ⟨stack,t⟩
    · exact h.link_sep c p ⟨stack,link⟩
  · rw [h.output] at slot
    rcases h.shared sh with yes | link
    · exact b.disjoint p slot yes
    · exact c.frameFixed _ factor_listed p ⟨c.link_in_frame p link,slot⟩

theorem InverseEntry.constant_word (j : Nat) (hj : j+8 ≤ 40) :
    constantWord (forward profile base u) (multiplyAddress (powerPC profile base)) j =
      constantWord s (multiplyAddress (powerPC profile base)) j := by
  rw [constantWord,constantWord,byteView_read64,byteView_read64,BitVec.ofNat_add,← BitVec.add_assoc]
  exact h.word c (shift_listed constants_suffix) j hj

include im
theorem InverseEntry.correction :
    FrMul.pack (correctionConstants (forward profile base u) (multiplyAddress (powerPC profile base))) = modulus := by
  unfold correctionConstants
  rw [h.constant_word c 0 (by decide),h.constant_word c 8 (by decide),
    h.constant_word c 16 (by decide),h.constant_word c 24 (by decide)]
  exact im.constants

end

variable {profile : Profile} {base : Val} {s u : Cpu}

def InverseEntry.power (c : Invocation profile base s) (h : InverseEntry profile base s u)
    (b : Basis profile base s) (im : InverseImage c) : FrPow.X86_64.Invocation (powerPC profile base) where
  cpu := forward profile base u
  authority := fullAuthority c
  pc := rfl
  live := h.live
  code := fun w j fit => (congrArg UInt8.ofBitVec (h.cell (shift_listed (power_suffix w)) _
    (caller_region_contains_offset _ (c.fixedValid _ (shift_listed (power_suffix w))) j fit))).trans (im.code w j fit)
  codeExtent := fun w => c.fixedValid _ (shift_listed (power_suffix w))
  codeAccess := fun w => (im.grant w).code
  product := fun j fit => (congrArg UInt8.ofBitVec (h.cell (shift_listed product_suffix) _
    (caller_region_contains_offset _ (c.fixedValid _ (shift_listed product_suffix)) j fit))).trans (im.product j fit)
  productExtent := c.fixedValid _ (shift_listed product_suffix)
  productAccess := im.productGrant.code
  stackAvailable := (h.alignment c).1
  stackAligned := (h.alignment c).2
  stackRead := fun p hit => c.readable p (.inr (.inl (h.stack_inside c hit)))
  stackWrite := fun p hit =>
    let a := c.writable p (.inl (h.stack_inside c hit))
    ⟨a.1,.inl a.2⟩
  returnExtent := by rw [h.linkArea]; exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.frame_valid (by change 328+8 ≤ 392;decide)
  returnRead := by rw [h.linkArea]; exact fun p hit => c.readable p (.inr (.inl (c.link_in_frame p hit)))
  returnTarget := by
    rw [forward_stack]
    change canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
    rw [h.link]; exact (c.parentExecute.code 100 (by cases profile <;> decide +kernel)).1
  returnSeparate := by rw [h.linkArea]; exact h.link_sep c
  outputReturn := by rw [h.output,h.linkArea]; exact fun p hit => c.frameFixed _ factor_listed p ⟨c.link_in_frame p hit.2,hit.1⟩
  inputExtent := by rw [h.source]; exact c.fixedValid _ input_listed
  inputRead := by rw [h.source]; exact fun p hit => c.readable p (.inl ⟨_,input_listed,hit⟩)
  outputExtent := by rw [h.output]; exact c.fixedValid _ factor_listed
  outputWrite := by rw [h.output]; exact fun p hit => ⟨(c.readable p (slot_held hit)).1,.inr hit⟩
  stackInput := by rw [h.source]; exact h.stack_sep c input_listed
  stackOutput := by rw [h.output]; exact h.stack_sep c factor_listed
  oneExtent := c.fixedValid _ (shift_listed one_suffix)
  oneRead := fun p hit => c.readable p (.inl ⟨_,shift_listed one_suffix,hit⟩)
  oneMatch := (h.block c (shift_listed one_suffix) (by rfl)).trans im.one
  stackOne := h.stack_sep c (shift_listed one_suffix)
  expExtent := by rw [forward_exponent]; exact c.fixedValid _ (shift_listed exponent_suffix)
  expRead := by rw [forward_exponent]; exact fun p hit => c.readable p (.inl ⟨_,shift_listed exponent_suffix,hit⟩)
  stackExp := by rw [forward_exponent]; exact h.stack_sep c (shift_listed exponent_suffix)
  poolExtent := c.fixedValid _ (shift_listed constants_suffix)
  poolRead := fun p hit => c.readable p (.inl ⟨_,shift_listed constants_suffix,hit⟩)
  modulusMatches := h.correction c im
  inverseMatches := (h.constant_word c 32 (by decide)).trans im.inverse
  stackPool := h.stack_sep c (shift_listed constants_suffix)
  canonicalInput := by
    rw [h.source]
    change (readLimbs (byteView u.mem) (shiftInput s).base).value < _
    rw [h.block c input_listed (by rfl)]
    exact b.canonical
  partition := h.partition c b

def InverseEntry.call (c : Invocation profile base s) (h : InverseEntry profile base s u)
    (b : Basis profile base s) (im : InverseImage c) : FrPow.X86_64.Inverse.Invocation (invertBase profile base) where
  cpu := u
  pc := h.pc
  child := h.power c b im
  childCPU := rfl
  code := fun j fit => (congrArg UInt8.ofBitVec (h.cell (shift_listed inverse_suffix) _
    (caller_region_contains_offset _ (c.fixedValid _ (shift_listed inverse_suffix)) j fit))).trans (im.prefixCode j fit)
  codeValid := c.fixedValid _ (shift_listed inverse_suffix)
  codeAccess := im.prefixGrant.code
  codeStack := fun p hit => c.frameFixed _ (shift_listed inverse_suffix) p ⟨h.stack_inside c hit.2,hit.1⟩
  codeOutput := by
    change (FrPow.X86_64.Inverse.codeArea (invertBase profile base)).Disjoint (outputArea (forward profile base u))
    rw [h.output]
    exact fun p hit => b.disjoint p hit.2 (immutable_hit (suffix_immutable inverse_suffix) hit.1)
  exponent := by
    change (readLimbs (byteView u.mem) (exponentInput (forward profile base u)).base).value = inverseExponent
    rw [forward_exponent,h.block c (shift_listed exponent_suffix) (by rfl)]
    exact im.expValue

end Crypto.Kzg.Interpolate.X86_64
