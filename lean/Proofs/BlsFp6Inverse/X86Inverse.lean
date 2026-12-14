import Proofs.BlsFp6Inverse.X86ChildBounds
import Proofs.BlsFp2Inverse.X86Paired

namespace Crypto.BlsFp6Inverse.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion frame_base_end)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2Inverse.X86_64 (childAuthority)
open Crypto.BlsFpMul.X86_64 (readLimbs Readable)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2Inverse.X86_64 (ScopeFits limbs_view)

namespace Quadratic
export Crypto.BlsFp2Inverse.X86_64 (Invocation frame scope layout incomingReturn codeArea codeBase
  codeBytes constants target resume exponentArea oneArea pool inverseAt codeMember stackBytes)
export Crypto.BlsFp2Inverse (inputArea outputArea)
end Quadratic

def inverseSite : Site := ⟨4, .inverse (.work 3)⟩

def inverseAuthority {base : Val} (c : Invocation base) (child : Cpu) :=
  childAuthority c.authority (Quadratic.scope hasADX (inverseBase c.cpu) child)

private theorem nested_frame {origin child : Cpu} {off : Nat} (atChild : Entered origin child inverseSite off) :
    Quadratic.frame child = regionSlice (frame origin) 0 1160 := by
  rw [Quadratic.frame, stackRegion, atChild.sp]
  change (⟨origin.regs.get .rsp - 536#64 - 8#64 - 1160#64, 1160⟩ : Region) =
    ⟨origin.regs.get .rsp - 1704#64 + 0#64, 1160⟩
  rw [BitVec.sub_sub, BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem frame_child {base : Val} (c : Invocation base) {child : Cpu} {off : Nat}
    (atChild : Entered c.cpu child inverseSite off) (p : Val) (atFrame : (Quadratic.frame child).Contains p) :
    (layout c.cpu).child.Contains p := by
  rw [nested_frame atChild] at atFrame
  rw [child_slice]
  have loc : regionSlice (frame c.cpu) 0 1160 = regionSlice (regionSlice (frame c.cpu) 0 1168) 0 1160 := by
    simp [regionSlice]
  rw [loc] at atFrame
  exact regionSlice_inside _ _ _
    (regionSlice_valid _ _ _ (frame_valid c) (by change 1168 ≤ 1704; decide))
    (by change 1160 ≤ 1168; decide) _ atFrame

private theorem read_constants {base : Val} (c : Invocation base) {child : Cpu}
    (ctx : Context c.cpu child) (area : Region) (valid : area.Valid) (fits : 48 ≤ area.bytes)
    (included : ∀ p, (⟨area.base, 48⟩ : Region).Contains p → Quadratic.constants hasADX (inverseBase c.cpu) p) :
    readLimbs child.mem area.base = readLimbs c.cpu.mem area.base := by
  rw [limbs_view, limbs_view]
  apply words_agree
  · change area.base.toNat + 48 ≤ 2^64
    have good := valid
    change area.base.toNat + area.bytes ≤ 2^64 at good
    omega
  · exact fun p held => ctx.constants p (.inl (included p held))

private theorem nested_writable {base : Val} (c : Invocation base) {child : Cpu} {off : Nat}
    (entry : Entered c.cpu child inverseSite off) (p : Val)
    (write : (Quadratic.scope hasADX (inverseBase c.cpu) child).exclusive p) : (scope c.cpu).exclusive p := by
  rcases write with output | frame
  · have dst := entry.arg1 (.work 4) rfl
    change (⟨child.regs.get .rsi, 96⟩ : Region).Contains p at output
    rw [dst] at output
    exact output_exclusive c 4 p output
  · exact .inr (child_inside c p (frame_child c entry p frame))

theorem inverse_fits {base : Val} (c : Invocation base) {child : Cpu} {off : Nat}
    (entry : Entered c.cpu child inverseSite off) :
    ScopeFits (Quadratic.scope hasADX (inverseBase c.cpu) child) (scope c.cpu) := by
  refine ⟨?_, nested_writable c entry⟩
  intro p hit
  rcases hit with shared | written
  · rcases shared with image | const | link | input
    · obtain ⟨i, held⟩ := image
      exact .inl (.inl ⟨.inverse i, held⟩)
    · exact .inl (.inr (.inl (.inl const)))
    · exact .inr (.inr (child_inside c p (link_inside (c := c) entry p link)))
    · have src := entry.arg0 (.work 3) rfl
      change (⟨child.regs.get .rdi, 96⟩ : Region).Contains p at input
      rw [src] at input
      exact .inr (output_exclusive c 3 p input)
  · exact .inr (nested_writable c entry p written)

private theorem canonical_code {base : Val} (c : Invocation base) (i : Image) (offset : Nat)
    (fits : offset < Crypto.Keccak256.byteLength i.bytes) :
    canonical (i.address c.cpu + BitVec.ofNat 64 offset) = true :=
  ((c.codeRights i).code offset fits).1

private theorem canonical_image_base {base : Val} (c : Invocation base) (image : Image)
    (nonempty : 0 < Crypto.Keccak256.byteLength image.bytes) :
    canonical (image.address c.cpu) = true := by
  have bound := canonical_code c image 0 nonempty
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at bound
  exact bound

set_option maxRecDepth 14000 in
private theorem canonical_inverse_callee {base : Val} (c : Invocation base)
    (site : Crypto.BlsFp2Inverse.Site) : canonical (Quadratic.target hasADX site (inverseBase c.cpu)) = true := by
  rw [Crypto.BlsFp2Inverse.X86_64.target_image]
  have mul : 0 < Crypto.Keccak256.byteLength (Image.inverse .multiply).bytes := by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  have add : 0 < Crypto.Keccak256.byteLength (Image.inverse .add).bytes := by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  have inv : 0 < Crypto.Keccak256.byteLength (Image.inverse .inverse).bytes := by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  have neg : 0 < Crypto.Keccak256.byteLength (Image.inverse .negate).bytes := by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  cases site with
  | squareReal => exact canonical_image_base c (.inverse .multiply) mul
  | squareImag => exact canonical_image_base c (.inverse .multiply) mul
  | real => exact canonical_image_base c (.inverse .multiply) mul
  | imagMagnitude => exact canonical_image_base c (.inverse .multiply) mul
  | norm => exact canonical_image_base c (.inverse .add) add
  | invertNorm => exact canonical_image_base c (.inverse .inverse) inv
  | imag => exact canonical_image_base c (.inverse .negate) neg

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12500000 in
noncomputable def inverse_invocation {base : Val} (c : Invocation base) {child : Cpu} {off : Nat}
    (entry : Entered c.cpu child inverseSite off) (ctx : Context c.cpu child)
    (member : (inverseSite, off) ∈ stages)
    (ready : reduced (read (layout c.cpu) child.mem (.work 3))) :
    Quadratic.Invocation hasADX (inverseBase c.cpu) := by
  let b := inverseBase c.cpu
  let a := inverseAuthority c child
  let src := Operand.work 3
  let dst := Operand.work 4
  have inAddr : child.regs.get .rdi = src.address (layout c.cpu) := entry.arg0 src rfl
  have outAddr : child.regs.get .rsi = dst.address (layout c.cpu) := entry.arg1 dst rfl
  have input : Quadratic.inputArea (Quadratic.layout child) = src.region (layout c.cpu) := by
    change (⟨child.regs.get .rdi, 96⟩ : Region) = _
    rw [inAddr]
    rfl
  have output : Quadratic.outputArea (Quadratic.layout child) = dst.region (layout c.cpu) := by
    change (⟨child.regs.get .rsi, 96⟩ : Region) = _
    rw [outAddr]
    rfl
  have sp : child.regs.get .rsp = c.cpu.regs.get .rsp - 544#64 := by
    rw [entry.sp]
    change c.cpu.regs.get .rsp - 536#64 - 8#64 = _
    rw [BitVec.sub_sub]
    rfl
  have safe := c.stackAvailable
  change 1704 ≤ _ at safe
  have endpoint := frame_base_end (c.cpu.regs.get .rsp) 544 (by omega)
  have narrowed_const (area : Region) (valid : area.Valid)
      (kind : ∀ p, area.Contains p → Quadratic.constants hasADX (inverseBase c.cpu) p) : Readable area a := by
    refine ⟨valid, ?_⟩
    intro p inside
    obtain ⟨addr, grant⟩ := c.readConstants p (.inl (kind p inside))
    exact ⟨addr, grant, .inl (.inr (.inl (kind p inside)))⟩
  have under (p : Val) (sub : (Quadratic.scope hasADX b child).exclusive p) := nested_writable c entry p sub
  have narrow_code (i : Crypto.BlsFp2Inverse.X86_64.Image) :
      Crypto.Poly1305.X86_64.CodeAuthority (Quadratic.codeBytes hasADX i) (Quadratic.codeBase hasADX b i) a := by
    have authority := c.codeRights (.inverse i)
    refine ⟨?_, fun p h => authority.separate p h.1 ∘ And.left⟩
    intro offset within
    obtain ⟨addr, allow⟩ := authority.code offset within
    refine ⟨addr, allow, .inl (.inl ⟨i, ?_⟩)⟩
    exact caller_region_contains_offset _ (c.codeValid (.inverse i)) offset within
  refine {
    cpu := child
    authority := a
    pc := entry.pc
    live := entry.live
    loadedCode := fun i => ctx.mapped (.inverse i)
    executeCode := fun i j h => (narrow_code i).code j h
    codeRights := narrow_code
    codeValid := fun i => c.codeValid (.inverse i)
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩
    canonicalCallee := canonical_inverse_callee c
    canonicalResume := ?_
    canonicalInversePower := canonical_image_base c (.inverse .power) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
    canonicalPowerReturn := canonical_code c (.inverse .inverse) 35 (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
    canonicalReturn := ?_
    stackAvailable := ?_
    stackAligned := ?_
    inputAligned := ?_
    outputAligned := ?_
    exponentAligned := c.exponentAligned
    poolAligned := c.poolAligned
    inputValid := input.symm ▸ src.valid (valid_layout c)
    outputValid := output.symm ▸ dst.valid (valid_layout c)
    linkValid := ?_
    inputOutput := ?_
    inputStack := ?_
    outputStack := ?_
    noCodeWrite := fun p wrote code => c.separated p (under p wrote) (.inl (by
      obtain ⟨i, hi⟩ := code
      exact ⟨.inverse i, hi⟩))
    noConstantsWrite := fun p wrote held => c.separated p (under p wrote) (.inr (.inl (.inl held)))
    noLinkWrite := ?_
    readInput := ?_
    readOutput := ?_
    writeOutput := ?_
    readStack := ?_
    writeStack := ?_
    readLink := ?_
    readExponent := narrowed_const _ c.exponentValid (fun p hit => .inl hit)
    readOne := narrowed_const _ c.oneValid (fun p hit => .inr (.inl hit))
    readPool := narrowed_const _ c.poolValid (fun p hit => .inr (.inr (.inl hit)))
    readAddPool := narrowed_const _ c.addValid (fun p hit => .inr (.inr (.inr (.inl hit))))
    readNegPool := narrowed_const _ c.negValid (fun p hit => .inr (.inr (.inr (.inr hit))))
    addMatch := (read_constants c ctx _ c.addValid (by change 48 ≤ 48; decide)
      (fun p h => .inr (.inr (.inr (.inl h))))).trans c.addMatch
    negMatch := (read_constants c ctx _ c.negValid (by change 48 ≤ 48; decide)
      (fun p h => .inr (.inr (.inr (.inr h))))).trans c.negMatch
    canonical := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_ }
  · intro site
    change canonical (b + BitVec.ofNat 64 (site.x86Offset + 5)) = true
    have inside : site.x86Offset + 5 < Crypto.Keccak256.byteLength (Image.inverse .wrapper).bytes := by
      cases ‹FeatureProfile› with | mk fast => cases fast <;> cases site <;> decide +kernel
    exact canonical_code c (.inverse .wrapper) (site.x86Offset + 5) inside
  · rw [entry.continuation]
    have valid := c.canonicalLink (inverseSite, off) member
    change canonical (resume off base) = true at valid
    exact (congrArg (resume off) c.pc).symm ▸ valid
  · rw [sp]
    change 1160 ≤ _
    omega
  · rw [sp]
    have aligned := c.stackAligned
    omega
  · change (child.regs.get .rdi).toNat % 8 = 0
    rw [inAddr]
    have nonwrap := frame_base_end (c.cpu.regs.get .rsp) 536 (by omega)
    have aligned := c.stackAligned
    change (c.cpu.regs.get .rsp - 536#64 + 288#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · change (child.regs.get .rsi).toNat % 8 = 0
    rw [outAddr]
    have nonwrap := frame_base_end (c.cpu.regs.get .rsp) 536 (by omega)
    have aligned := c.stackAligned
    change (c.cpu.regs.get .rsp - 536#64 + 384#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [Quadratic.incomingReturn, link_slice entry]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1704; decide)
  · rw [input, output]
    exact Operand.disjoint (valid_layout c) (by decide)
  · intro p h
    exact src.outsideChild (valid_layout c) (input ▸ h.1) (frame_child c entry p h.2)
  · intro p h
    exact dst.outsideChild (valid_layout c) (output ▸ h.1) (frame_child c entry p h.2)
  · intro p wrote held
    rcases wrote with out | stack
    · exact dst.outsideChild (valid_layout c) (output ▸ out) (link_inside (c := c) entry p held)
    · rw [nested_frame entry] at stack
      change (⟨child.regs.get .rsp, 8⟩ : Region).Contains p at held
      rw [link_slice entry] at held
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1160 + 8 ≤ 1704; decide) p ⟨stack, held⟩
  · intro p held
    obtain ⟨addr, right⟩ := read_operand c src p (input ▸ held)
    exact ⟨addr, right, .inl (.inr (.inr (.inr held)))⟩
  · intro p held
    obtain ⟨addr, right⟩ := read_operand c dst p (output ▸ held)
    exact ⟨addr, right, .inr (.inl held)⟩
  · intro p held
    obtain ⟨addr, right⟩ := write_operand c 4 p (output ▸ held)
    exact ⟨addr, right, .inl held⟩
  · intro p held
    obtain ⟨addr, right⟩ := c.readStack p (child_inside c p (frame_child c entry p held))
    exact ⟨addr, right, .inr (.inr held)⟩
  · intro p held
    obtain ⟨addr, right⟩ := c.writeStack p (child_inside c p (frame_child c entry p held))
    exact ⟨addr, right, .inr held⟩
  · intro p held
    obtain ⟨addr, right⟩ := c.readStack p (child_inside c p (link_inside (c := c) entry p held))
    exact ⟨addr, right, .inl (.inr (.inr (.inl held)))⟩
  · unfold Crypto.BlsFp2Square.X86_64.readCoefficients
    change (Crypto.BlsFpNeg.ARM64.readWords (byteView child.mem) (child.regs.get .rdi)).value < _ ∧
      (Crypto.BlsFpNeg.ARM64.readWords (byteView child.mem) (child.regs.get .rdi + 48#64)).value < _
    rw [← limbs_view, ← limbs_view, inAddr]
    exact ready
  · exact (congrArg Crypto.BlsFpNeg.Words.value
      (read_constants c ctx _ c.exponentValid (by change 48 ≤ 48; decide) (fun p hit => .inl hit))).trans c.exponentMatch
  · exact (congrArg Crypto.BlsFpNeg.Words.value
      (read_constants c ctx _ c.oneValid (by change 48 ≤ 48; decide) (fun p hit => .inr (.inl hit)))).trans c.oneMatch
  · rw [limbs_view]
    exact (kept_pool c ctx).1
  · exact (kept_pool c ctx).2

end Crypto.BlsFp6Inverse.X86_64
