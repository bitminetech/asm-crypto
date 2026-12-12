import Proofs.Ed25519PublicKey.X86QualifiedStages

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment savedReg platformState)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.ARM64.Imported (address_delta address_reconstruct)

def savedArea (s : Cpu) := regionSlice (rootFrame s) 1368 48

def Saved (s out : Cpu) : Prop :=
  ∀ i : Fin 6, out.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i)

theorem savedArea_base {profile base root auth} (_ : Layout profile base root auth) :
    (savedArea root).base = savedBase root := by
  unfold savedArea rootFrame savedBase
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem savedProtected {profile base root auth} (layout : Layout profile base root auth)
    {p : Val} (h : (savedArea root).Contains p) : (scope profile base root).protected p :=
  .inr (.inl (regionSlice_inside _ _ _ (stackRegion_valid _ _ layout.stackSpace) (by decide : 1368 + 48 ≤ 1416) p h))

theorem savedStack {profile base root auth} (layout : Layout profile base root auth)
    {p : Val} (h : (savedArea root).Contains p) : (rootFrame root).Contains p :=
  regionSlice_inside _ _ _ (stackRegion_valid _ _ layout.stackSpace) (by decide : 1368 + 48 ≤ 1416) p h

set_option maxRecDepth 8192 in
theorem savedCallDistance {profile base root auth} (layout : Layout profile base root auth)
    {p : Val} (h : (savedArea root).Contains p) : 8 ≤ (p - (callSlot root).base).toNat := by
  have delta : ((savedArea root).base - (callSlot root).base).toNat = 208 := by
    rw [savedArea_base layout, callSlotBase layout, savedBase]
    have diff : root.regs.get .rsp - 48#64 - (root.regs.get .rsp - 256#64) = 208#64 := by bv_omega
    rw [diff]
    rfl
  have byte (q : Nat) (fit : q < 48) :
      (((savedArea root).base + BitVec.ofNat 64 q) - (callSlot root).base).toNat = 208 + q := by
    have offset : (savedArea root).base - (callSlot root).base = 208#64 := BitVec.eq_of_toNat_eq delta
    rw [show (savedArea root).base + BitVec.ofNat 64 q - (callSlot root).base =
      ((savedArea root).base - (callSlot root).base) + BitVec.ofNat 64 q by bv_omega,
      offset, ← show BitVec.ofNat 64 208 = 208#64 from rfl, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have le : (savedArea root).base.toNat ≤ p.toNat := h.1
  have q : (p - (savedArea root).base).toNat < 48 := by
    rw [BitVec.toNat_sub_of_le le]
    have near : p.toNat < (savedArea root).base.toNat + 48 := h.2
    omega
  have val := byte (p - (savedArea root).base).toNat q
  rw [address_reconstruct (savedArea root).base p] at val
  omega

theorem Saved.transfer {profile base root auth s t} (layout : Layout profile base root auth)
    (kept : ∀ p, (savedArea root).Contains p → t.mem.read p = s.mem.read p)
    (saved : Saved root s) : Saved root t := by
  intro i
  have size : savedOffset i + 8 ≤ (savedArea root).bytes := by
    change savedOffset i + 8 ≤ 48
    unfold savedOffset
    have := i.isLt
    omega
  have valid := Crypto.HMACSHA256.regionSlice_valid (rootFrame root) 1368 48
    (stackRegion_valid _ _ layout.stackSpace) (by change _ ≤ 1416; decide)
  have word := readWordIn (savedArea root) valid (savedOffset i) size kept
  exact (by rw [savedArea_base layout] at word; exact word.trans (saved i))

theorem Scheduled.keepsSaved {profile base root auth} {env : Environment (scope profile base root)}
    {tick s events out} (ran : Scheduled profile base auth env tick s events out)
    (layout : Layout profile base root auth)
    (owned : ∀ p, (savedArea root).Contains p → ∀ e ∈ events, ¬Crypto.X86_64.ObservedByte e.2.2 true p)
    (saved : Saved root s) : Saved root out :=
  saved.transfer layout (fun p held => ran.keepsCells p (savedProtected layout held) (owned p held))

private theorem savedApartSlice {profile base root auth} (layout : Layout profile base root auth)
    {off bytes : Nat} (fits : off + bytes ≤ 1368) {p : Val} (held : (savedArea root).Contains p) :
    ¬(regionSlice (rootFrame root) off bytes).Contains p := by
  intro overlap
  exact regionSlices_disjoint _ off bytes 1368 48 (stackRegion_valid _ _ layout.stackSpace) fits
    (by change _ ≤ 1416; decide) p ⟨overlap, held⟩

theorem expandAwaySave {profile base root auth entered} (layout : Layout profile base root auth)
    (abi : ExpandABI base root entered) {p : Val} (held : (savedArea root).Contains p) :
    ¬(Expand.X86_64.rootScope profile (expandBase base) entered).exclusive p := by
  have frame : Expand.X86_64.frameRegion entered = regionSlice (rootFrame root) 0 1160 := by
    unfold Expand.X86_64.frameRegion rootFrame
    rw [abi.stack, stackRegion_slice _ _ _ _ (by decide)]
    unfold Crypto.HMACSHA256.stackRegion
    rw [BitVec.sub_sub]
    rfl
  have output : Expand.X86_64.outputRegion entered = regionSlice (rootFrame root) 1168 64 := by
    unfold Expand.X86_64.outputRegion rootFrame
    rw [abi.result, stackRegion_slice _ _ _ _ (by decide)]
  change ¬((Expand.X86_64.outputRegion entered).Contains p ∨ (Expand.X86_64.frameRegion entered).Contains p)
  rw [frame, output]
  exact fun h => h.elim (savedApartSlice layout (by decide) held) (savedApartSlice layout (by decide) held)

theorem multiplyAwaySave {profile base root auth entered} (layout : Layout profile base root auth)
    (abi : MultiplyABI base root entered) {p : Val} (held : (savedArea root).Contains p) :
    ¬(PointMul.X86_64.borrow (mulBase base) entered).exclusive p := by
  have frame : PointMul.X86_64.stackRegion entered = regionSlice (rootFrame root) 0 1160 := by
    unfold PointMul.X86_64.stackRegion rootFrame
    rw [abi.stack, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have output : PointMul.X86_64.outputRegion entered = regionSlice (rootFrame root) 1232 128 := by
    unfold PointMul.X86_64.outputRegion rootFrame
    rw [abi.result, stackRegion_slice _ _ _ _ (by decide)]
    congr 1
    bv_omega
  change ¬((PointMul.X86_64.stackRegion entered).Contains p ∨ (PointMul.X86_64.outputRegion entered).Contains p)
  rw [frame, output]
  exact fun h => h.elim (savedApartSlice layout (by decide) held) (savedApartSlice layout (by decide) held)

theorem encodeAwaySave {profile base root auth entered} (layout : Layout profile base root auth)
    (abi : EncodeABI base root entered) (apart : (outputRegion root).Disjoint (rootFrame root))
    {p : Val} (held : (savedArea root).Contains p) :
    ¬(PointEncode.X86_64.borrow (encodeBase base) entered).exclusive p := by
  have frame : PointEncode.X86_64.stackRegion entered = regionSlice (rootFrame root) 768 392 := by
    unfold PointEncode.X86_64.stackRegion rootFrame
    rw [abi.stack, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  have output : PointEncode.X86_64.outputRegion entered = outputRegion root := by
    unfold PointEncode.X86_64.outputRegion outputRegion
    rw [abi.result]
  change ¬((PointEncode.X86_64.stackRegion entered).Contains p ∨ (PointEncode.X86_64.outputRegion entered).Contains p)
  rw [frame, output]
  exact fun h => h.elim (savedApartSlice layout (by decide) held) (fun hit => apart p ⟨hit, savedStack layout held⟩)

private theorem ExecutableForm.platform {s i data} (form : ExecutableForm s i data) :
    platformState (step i s) = platformState s := by
  cases form with
  | wrapperNop live => rw [wrapperNop_step _ live]; rfl
  | expand form => exact form.effects.1
  | multiply live form =>
    cases form with
    | standard f _ => exact f.platform _ live
    | seed f _ => exact f.platform _ live
    | control _ _ _ frame => exact frame
  | encode live form =>
    cases form with
    | standard f _ => exact f.platform _ live
    | seed f _ => exact f.platform _ live
    | freeze f _ => exact f.platform _ live

theorem Scheduled.platform {profile base auth sc} {env : Environment sc} {tick s events out}
    (ran : Scheduled profile base auth env tick s events out) :
    platformState out = platformState s := by
  induction ran with
  | nil => rfl
  | step _ form _ _ _ ih => exact ih.trans form.platform

end Crypto.Ed25519.PublicKey.X86_64.Qualified
