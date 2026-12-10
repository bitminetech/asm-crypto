import Proofs.BlsFp2SignBit.X86StandardResources

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset disjoint_subsets)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)

abbrev childScope (base : Val) (actual : Cpu) := Crypto.BlsFpSignBit.X86_64.StandardCall.scope (signBase base) actual

structure ChildPoint {base : Val} (parent : Invocation base) (upper : Bool) (actual : Cpu) : Prop where
  pc : actual.rip = signBase base
  live : actual.ms = none
  sp : stack actual = stack parent.cpu - 64#64
  input : actual.regs.get .rdi = (coefficient parent.cpu upper).base
  output : actual.regs.get .rsi = (localSign parent.cpu).base
  target : canonical (actual.mem.readSize .q (stack actual)) = true
  images : ∀ r : Crypto.BlsFpSignBit.X86_64.StandardCall.Image, loaded r.bytes (r.address (signBase base)) actual
  inputCanonical : (readLimbs actual.mem (coefficient parent.cpu upper).base).value < modulus
  parentModulus : readLimbs actual.mem (constantPool base).base = modulusWords
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords actual
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord actual
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (Crypto.BlsFpSignBit.X86_64.StandardCall.canonicalBase (signBase base))) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

variable {base : Val} {parent : Invocation base} {upper : Bool} {actual : Cpu}

theorem ChildPoint.frame (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.X86_64.StandardCall.wideStack actual = componentWide parent.cpu := component_stack _ _ g.sp

theorem ChildPoint.owned (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.X86_64.StandardCall.ownedStack actual = componentOwned parent.cpu := by
  unfold Crypto.BlsFpSignBit.X86_64.StandardCall.ownedStack
  rw [g.frame]
  simp [componentWide, componentOwned, regionSlice]

theorem ChildPoint.link (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.X86_64.StandardCall.linkageRegion actual = componentLink parent.cpu := by
  unfold Crypto.BlsFpSignBit.X86_64.StandardCall.linkageRegion Crypto.BlsFpCanonical.X86_64.StandardCall.stack
  change (⟨stack actual, 8⟩ : Region) = _
  rw [g.sp]
  simp [wideStack, componentLink, regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem ChildPoint.input_region (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.X86_64.StandardCall.inputRegion actual = coefficient parent.cpu upper := by
  unfold Crypto.BlsFpSignBit.X86_64.StandardCall.inputRegion
  rw [g.input]
  rfl

theorem ChildPoint.output_region (g : ChildPoint parent upper actual) :
    Crypto.BlsFpSignBit.X86_64.StandardCall.outputRegion actual = localSign parent.cpu := by
  unfold Crypto.BlsFpSignBit.X86_64.StandardCall.outputRegion
  rw [g.output]
  rfl

theorem ChildPoint.coefficient_valid (_ : ChildPoint parent upper actual) : (coefficient parent.cpu upper).Valid := by
  apply regionSlice_valid _ _ _ parent.inputValid
  cases upper <;> simp [inputRegion]

theorem ChildPoint.coefficient_inside (_ : ChildPoint parent upper actual) (p : Val) :
    (coefficient parent.cpu upper).Contains p → (inputRegion parent.cpu).Contains p := by
  apply regionSlice_inside _ _ _ parent.inputValid
  cases upper <;> simp [inputRegion]

theorem ChildPoint.slot_valid (_ : ChildPoint parent upper actual) : (localSign parent.cpu).Valid :=
  regionSlice_valid _ _ _ parent.stackValid (by change 288 + 8 ≤ 352; decide)

theorem ChildPoint.slot_in_frame (_ : ChildPoint parent upper actual) (p : Val) :
    (localSign parent.cpu).Contains p → (wideStack parent.cpu).Contains p :=
  regionSlice_inside _ _ _ parent.stackValid (by change 288 + 8 ≤ 352; decide) p

theorem ChildPoint.slot_in_owned (_ : ChildPoint parent upper actual) (p : Val) :
    (localSign parent.cpu).Contains p → (ownedStack parent.cpu).Contains p :=
  regionSlice_subset _ _ _ _ _ parent.stackValid (by decide) (by decide) (by change 344 ≤ 352; decide) p

theorem ChildPoint.owned_inside (_ : ChildPoint parent upper actual) (p : Val) :
    (componentOwned parent.cpu).Contains p → (ownedStack parent.cpu).Contains p :=
  regionSlice_subset _ _ _ _ _ parent.stackValid (by decide) (by decide) (by change 344 ≤ 352; decide) p

theorem ChildPoint.frame_shared (g : ChildPoint parent upper actual) (p : Val)
    (held : (Crypto.BlsFpSignBit.X86_64.StandardCall.wideStack actual).Contains p) : (childScope base actual).protected p := by
  rw [g.frame] at held
  have bounds : (wideStack parent.cpu).base.toNat ≤ p.toNat ∧
      p.toNat < (wideStack parent.cpu).base.toNat + 288 := by
    simpa [componentWide, regionSlice, Region.Contains] using held
  by_cases below : p.toNat < (wideStack parent.cpu).base.toNat + 280
  · apply Or.inr ∘ Or.inl
    rw [g.owned]
    simpa [componentOwned, regionSlice, Region.Contains] using And.intro bounds.1 below
  · apply Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [g.link]
    have room : (wideStack parent.cpu).base.toNat + 352 ≤ 2 ^ 64 := parent.stackValid
    have numeric : ((componentLink parent.cpu).base).toNat = (wideStack parent.cpu).base.toNat + 280 := by
      unfold componentLink regionSlice
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      exact Nat.mod_eq_of_lt (by omega)
    unfold Region.Contains
    rw [numeric]
    change (wideStack parent.cpu).base.toNat + 280 ≤ p.toNat ∧
      p.toNat < (wideStack parent.cpu).base.toNat + 280 + 8
    omega

end Crypto.BlsFp2SignBit.X86_64.StandardCall
