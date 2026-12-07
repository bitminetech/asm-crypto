import Proofs.BlsPsi2.ARMThroughAffine
import Proofs.BlsPsi2.ARMScaleChild

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2Mul (coeffs fieldValue read_field_agree)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

def scaleEntry (s : State) : State := childEntry .multiply s

def scaleScratch (s : State) : Region := Crypto.HMACSHA256.regionSlice (frame s) 1424 128

theorem scale_scratch_inside {base : Address} (c : Invocation base) {p : Address} :
    (scaleScratch c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1424+128 ≤ 1840; decide) p

theorem scale_scratch_valid {base : Address} (c : Invocation base) :
    (scaleScratch c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1424+128 ≤ 1840; decide)

theorem scale_scratch_base (s : State) : (scaleScratch s).base = s.sp-288#64-128#64 := by
  change s.sp-1840#64+1424#64 = _
  bv_omega

theorem coordinate_aligned (p : Address) (aligned : p.toNat % 8 = 0) (offset : Address)
    (multiple : offset.toNat % 8 = 0) : (p+offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,aligned,multiple]

attribute [local irreducible] atCall in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
theorem scale_admitted {base : Address} (c : Invocation base) {s : State} {events}
    (past : LinkedExecution (imageAt base) c.cpu events s) (done : ThroughAffine c s) :
    ScaleEntry (multiplyAt base) (scaleEntry s) := by
  let e := scaleEntry s
  let work := (scratch c.cpu).base
  let p := (pointArea c.cpu).base
  have pc : s.pc = base+BitVec.ofNat 64 (setupStart .multiply) := done.pc
  have setup := setup_effect .multiply s
  have walk := setup_linked .multiply pc (past.keeps_code (c.loaded .wrapper)) done.live
  have all := past.append walk
  have sp : e.sp = c.cpu.sp-288#64 := (childStack .multiply s).trans (setup.stack.trans done.stack)
  have memory : e.mem = s.mem := (childMemory .multiply s).trans setup.memory
  have outArg : e.readReg64 .x0 = p+192#64 := by
    rw [show e.readReg64 .x0 = (atCall .multiply s).readReg64 .x0 from childReg .multiply s 0#5 (by decide),
      setup.dst,done.point]
    rfl
  have inArg : e.readReg64 .x1 = work := by
    rw [show e.readReg64 .x1 = (atCall .multiply s).readReg64 .x1 from childReg .multiply s 1#5 (by decide),
      setup.src,done.stack]
    unfold work
    rw [scratch_shape]
    exact BitVec.add_zero _
  have scaleArg : e.readReg64 .x2 = (scalarArea base).base := by
    rw [show e.readReg64 .x2 = (atCall .multiply s).readReg64 .x2 from childReg .multiply s 2#5 (by decide),
      setup.scalar rfl,done.pc]
    change base+136#64+BitVec.ofInt 64 (arm64ScalarDelta-136) = base+BitVec.ofInt 64 arm64ScalarDelta
    rw [BitVec.add_assoc]
    rfl
  have output : scaleOutput e = temporary p := by
    change (⟨e.readReg64 .x0,96⟩ : Region) = _
    rw [outArg]; rfl
  have input : scaleInput e = Crypto.HMACSHA256.regionSlice (scratch c.cpu) 0 96 := by
    change (⟨e.readReg64 .x1,96⟩ : Region) = _
    rw [inArg]
    change (⟨work,96⟩ : Region) = ⟨work+0#64,96⟩
    rw [BitVec.add_zero]
  have scalar : scaleScalar e = scalarArea base := by
    change (⟨e.readReg64 .x2,48⟩ : Region) = _
    rw [scaleArg]; rfl
  have nested : Scale.stack e = scaleScratch c.cpu := by
    change (⟨e.sp-128#64,128⟩ : Region) = _
    rw [sp]
    exact congrArg (fun a => (⟨a,128⟩ : Region)) (scale_scratch_base c.cpu).symm
  have inScratch {a} (h : (scaleInput e).Contains a) : (scratch c.cpu).Contains a := by
    rw [input] at h
    exact regionSlice_inside _ _ _ (scratch_valid c) (by change 0+96 ≤ 192; decide) _ h
  have inPoint {a} (h : (scaleOutput e).Contains a) : (pointArea c.cpu).Contains a := by
    rw [output] at h
    exact coordinate_inside c.pointValid 2 _ h
  have inFrame {a} (h : (Scale.stack e).Contains a) : (frame c.cpu).Contains a := by
    rw [nested] at h
    exact scale_scratch_inside c h
  have readConst {a} (hit : constantMember base a) : e.mem.cells a = c.cpu.mem.cells a := by
    rw [memory]
    exact done.untouched a (fun inside => c.noConstantWrite a (.inr inside) hit)
  have pool {a} (h : (Scale.constants (multiplyAt base)).Contains a) : constantMember base a :=
    .inr (.inr (.inr (.inl h)))
  have aligned : e.sp &&& 15#64 = 0#64 := by
    rw [sp]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)
  have workAlign : work.toNat % 8 = 0 := by
    have t := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at t
    change e.sp.toNat &&& (2^4-1) = 0 at t
    rw [Nat.and_two_pow_sub_one_eq_mod] at t
    unfold work
    rw [scratch_shape]
    change (c.cpu.sp-288#64).toNat % 8 = 0
    rw [← sp]
    omega
  have noStackRead (g : Scale.Image) (a) (h : (Scale.stack e).Contains a) (j : (Scale.imageRegion (multiplyAt base) g).Contains a) :
      False := c.noCodeWrite a (.inr (inFrame h)) ⟨.multiply g,j⟩
  refine {
    pc := entered_pc .multiply pc, live := (childLive .multiply s).trans (setup.live.trans done.live),
    loaded := fun i => all.keeps_code (c.loaded (.multiply i)), codeValid := fun i => c.validCode (.multiply i),
    inputValid := input.symm ▸ regionSlice_valid _ _ _ (scratch_valid c) (by change 0+96 ≤ 192; decide),
    scalarValid := scalar.symm ▸ c.scalarValid, outputValid := output.symm ▸ coordinate_valid c.pointValid 2,
    stackValid := nested.symm ▸ scale_scratch_valid c, poolValid := c.mulPoolValid,
    stackInput := ?_, stackScalar := ?_, stackOutput := ?_,
    stackCode := fun i a h => noStackRead i a h.1 h.2,
    outputCode := fun i a h => c.noCodeWrite a (.inl (inPoint h.1)) ⟨.multiply i,h.2⟩,
    stackPool := fun a h => c.noConstantWrite a (.inr (inFrame h.1)) (pool h.2),
    outputPool := fun a h => c.noConstantWrite a (.inl (inPoint h.1)) (pool h.2),
    separated := fun a h => c.stackPoint a ⟨scratch_inside c (inScratch h.2),inPoint h.1⟩,
    outputScalar := ?_, readScalar := ?_,
    readInput := fun a h => keeps_read all a 1 (c.readStack a (scratch_inside c (inScratch h))),
    writeOutput := fun a h => keeps_write all a 1 (c.writePoint a (inPoint h)),
    readStack := fun a h => keeps_read all a 1 (c.readStack a (inFrame h)),
    writeStack := fun a h => keeps_write all a 1 (c.writeStack a (inFrame h)),
    readPool := fun a h => keeps_read all a 1 (c.readConstants a (pool h)),
    inputCanonical := ?_, scalarCanonical := ?_, modulus := ?_, inverse := ?_,
    stackAligned := by change (_ == _) = true; rw [aligned]; rfl,
    saveAligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ aligned (by decide),
    leafAligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ aligned (by decide),
    returnAligned := ?_,
    inputAligned := by change (e.readReg64 .x1).toNat % 8 = 0; rw [inArg]; exact workAlign,
    scalarAligned := by change (e.readReg64 .x2).toNat % 8 = 0; rw [scaleArg]; exact c.scalarAligned,
    outputAligned := by
      change (e.readReg64 .x0).toNat % 8 = 0
      rw [outArg]
      exact coordinate_aligned p c.alignedPoint 192#64 (by decide)
  }
  · intro a h
    have apart : (scaleScratch c.cpu).Disjoint (scratch c.cpu) :=
      regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 1424+128 ≤ 1552; decide)
        (by change 1552+192 ≤ 1840; decide)
    exact apart a ⟨nested ▸ h.1,inScratch h.2⟩
  · intro a h
    exact c.noConstantWrite a (.inr (inFrame h.1)) (.inl (scalar ▸ h.2))
  · exact fun a h => c.stackPoint a ⟨inFrame h.1,inPoint h.2⟩
  · exact fun a h => c.noConstantWrite a (.inl (inPoint h.1)) (.inl (scalar ▸ h.2))
  · exact fun a h => keeps_read all a 1 (c.readConstants a (.inl (scalar ▸ h)))
  · have xy := congrArg Prod.fst done.xy
    change (coeffs s.mem work).values = (BlsG2Affine.reference (originalPoint c.cpu)).1 at xy
    change BlsFp6Mul.reduced (coeffs e.mem (e.readReg64 .x1)).values
    rw [memory,inArg,xy]
    exact ⟨BlsFpSqrt.fromFp_canonical _,BlsFpSqrt.fromFp_canonical _⟩
  · change fieldValue e.mem (e.readReg64 .x2) < _
    rw [scaleArg,fieldValue]
    have agreement : BlsFpNeg.ARM64.readWords e.mem (scalarArea base).base =
        BlsFpNeg.ARM64.readWords c.cpu.mem (scalarArea base).base :=
      read_field_agree (scalarArea base).base c.scalarValid (fun a h => readConst (.inl h))
    rw [agreement,c.scalarValue]
    decide +kernel
  · let poolRegion := Scale.constants (multiplyAt base)
    have fit : (BlsFp2Mul.fieldRegion poolRegion.base).Valid := by
      have hi := c.mulPoolValid
      change poolRegion.base.toNat+56 ≤ 2^64 at hi
      change poolRegion.base.toNat+48 ≤ 2^64
      omega
    rw [read_field_agree _ fit (fun a inside => readConst (pool (by
      change poolRegion.base.toNat ≤ a.toNat ∧ a.toNat < poolRegion.base.toNat+48 at inside
      change poolRegion.base.toNat ≤ a.toNat ∧ a.toNat < poolRegion.base.toNat+56
      exact ⟨inside.1,by have := inside.2; omega⟩)))]
    exact c.mulModulus
  · rw [← c.mulInverse]
    apply read64_eq_of_cells
    intro i
    apply readConst ∘ pool
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.mulPoolValid _ (by change 48 + i.val < 56; have := i.isLt; omega)
  · have link : e.readReg64 .lr = base+152#64 := by
      rw [show e.readReg64 .lr = _ from childLink .multiply s,call_site .multiply pc,BitVec.add_assoc]
      rfl
    rw [link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,c.alignedPC]
    decide

end Crypto.BlsPsi2.ARM64
