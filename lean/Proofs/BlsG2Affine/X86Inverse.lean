import Proofs.BlsG2Affine.X86Context
import Proofs.BlsFp2Inverse.X86Paired

namespace Crypto.BlsG2Affine.X86_64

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
  codeBytes constants target resume exponentArea oneArea pool addPool negPool inverseAt codeMember stackBytes)
export Crypto.BlsFp2Inverse (inputArea outputArea)
end Quadratic

def inverseSite : Site := ⟨.temporary 0, .inverse (.input 2)⟩

def inverseAuthority {base : Val} (c : Invocation base) (child : Cpu) :=
  childAuthority c.authority (Quadratic.scope accelerated (inverseBase c.cpu) child)

private theorem nested_frame {origin child : Cpu} {off : Nat} (atChild : Entered origin child inverseSite off) :
    Quadratic.frame child = regionSlice (frame origin) 0 1160 := by
  rw [Quadratic.frame, stackRegion, atChild.sp]
  change (⟨origin.regs.get .rsp - 344#64 - 8#64 - 1160#64, 1160⟩ : Region) =
    ⟨origin.regs.get .rsp - 1512#64 + 0#64, 1160⟩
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
    (regionSlice_valid _ _ _ (frame_valid c) (by change 1168 ≤ 1512; decide))
    (by change 1160 ≤ 1168; decide) _ atFrame

theorem read_constants {base : Val} (c : Invocation base) {child : Cpu}
    (ctx : Context c.cpu child) (area : Region) (valid : area.Valid) (fits : 48 ≤ area.bytes)
    (included : ∀ p, (⟨area.base, 48⟩ : Region).Contains p → constants c.cpu p) :
    readLimbs child.mem area.base = readLimbs c.cpu.mem area.base := by
  rw [limbs_view, limbs_view]
  apply words_agree
  · change area.base.toNat + 48 ≤ 2^64
    have good := valid
    change area.base.toNat + area.bytes ≤ 2^64 at good
    omega
  · exact fun p held => ctx.constants p (included p held)

private theorem nested_writable {base : Val} (c : Invocation base) {child : Cpu} {off : Nat}
    (entry : Entered c.cpu child inverseSite off) (p : Val)
    (write : (Quadratic.scope accelerated (inverseBase c.cpu) child).exclusive p) : (scope c.cpu).exclusive p := by
  rcases write with output | frame
  · have dst := entry.arg1 (.temporary 0) rfl
    change (⟨child.regs.get .rsi, 96⟩ : Region).Contains p at output
    rw [dst] at output
    exact output_exclusive c (.temporary 0) (by decide) p output
  · exact .inr (child_inside c p (frame_child c entry p frame))

theorem inverse_fits {base : Val} (c : Invocation base) {child : Cpu} {off : Nat}
    (entry : Entered c.cpu child inverseSite off) :
    ScopeFits (Quadratic.scope accelerated (inverseBase c.cpu) child) (scope c.cpu) := by
  refine ⟨?_, nested_writable c entry⟩
  intro p hit
  rcases hit with shared | written
  · rcases shared with image | const | link | input
    · obtain ⟨i, held⟩ := image
      exact .inl (.inl ⟨.inverse i, held⟩)
    · exact .inl (.inr (.inl (.inl const)))
    · exact .inr (.inr (child_inside c p (link_inside (c := c) entry p link)))
    · have src := entry.arg0 (.input 2) rfl
      change (⟨child.regs.get .rdi, 96⟩ : Region).Contains p at input
      rw [src] at input
      exact .inl (.inr (.inr (.inr (Operand.inside (valid_layout c) input))))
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

private theorem pool_bytes (fast : Bool) (base : Val) :
    (Quadratic.pool fast base).bytes = 56 := by cases fast <;> rfl

set_option maxRecDepth 14000 in
private theorem inverse_image_nonempty (fast : Bool) (image : Crypto.BlsFp2Inverse.X86_64.Image) :
    0 < Crypto.Keccak256.byteLength (Quadratic.codeBytes fast image) := by
  cases fast <;> cases image <;> decide +kernel

set_option maxRecDepth 14000 in
private theorem inverse_power_return_fits (fast : Bool) :
    35 < Crypto.Keccak256.byteLength (Quadratic.codeBytes fast .inverse) := by
  cases fast <;> decide +kernel

set_option maxRecDepth 14000 in
private theorem inverse_resume_fits (fast : Bool) (site : Crypto.BlsFp2Inverse.Site) :
    site.x86Offset + 5 < Crypto.Keccak256.byteLength (Quadratic.codeBytes fast .wrapper) := by
  cases fast <;> cases site <;> decide +kernel

set_option maxRecDepth 14000 in
private theorem canonical_inverse_callee {base : Val} (c : Invocation base)
    (site : Crypto.BlsFp2Inverse.Site) : canonical (Quadratic.target accelerated site (inverseBase c.cpu)) = true := by
  rw [Crypto.BlsFp2Inverse.X86_64.target_image]
  cases site with
  | squareReal => exact canonical_image_base c (.inverse .multiply) (inverse_image_nonempty accelerated .multiply)
  | squareImag => exact canonical_image_base c (.inverse .multiply) (inverse_image_nonempty accelerated .multiply)
  | real => exact canonical_image_base c (.inverse .multiply) (inverse_image_nonempty accelerated .multiply)
  | imagMagnitude => exact canonical_image_base c (.inverse .multiply) (inverse_image_nonempty accelerated .multiply)
  | norm => exact canonical_image_base c (.inverse .add) (inverse_image_nonempty accelerated .add)
  | invertNorm => exact canonical_image_base c (.inverse .inverse) (inverse_image_nonempty accelerated .inverse)
  | imag => exact canonical_image_base c (.inverse .negate) (inverse_image_nonempty accelerated .negate)

private theorem kept_word {base : Val} (c : Invocation base) {child : Cpu} (ctx : Context c.cpu child) :
    child.mem.readSize .q ((Quadratic.pool accelerated (inverseBase c.cpu)).base + 48#64) =
      c.cpu.mem.readSize .q ((Quadratic.pool accelerated (inverseBase c.cpu)).base + 48#64) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply ctx.constants
  apply Or.inl
  exact .inr (.inr (.inl (caller_region_contains_offset _ c.poolValid _ (by
    rw [pool_bytes]
    omega))))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12500000 in
noncomputable def inverse_invocation {base : Val} (c : Invocation base) {child : Cpu} {off : Nat}
    (entry : Entered c.cpu child inverseSite off) (ctx : Context c.cpu child)
    (member : (inverseSite, off) ∈ stages)
    (ready : reduced (read (layout c.cpu) child.mem (.input 2))) :
    Quadratic.Invocation accelerated (inverseBase c.cpu) := by
  let b := inverseBase c.cpu
  let a := inverseAuthority c child
  let src := Operand.input 2
  let dst := Operand.temporary 0
  have inAddr : child.regs.get .rdi = src.address (layout c.cpu) := entry.arg0 src rfl
  have outAddr : child.regs.get .rsi = dst.address (layout c.cpu) := entry.arg1 dst rfl
  have input : Quadratic.inputArea (Quadratic.layout child) = src.area (layout c.cpu) := by
    change (⟨child.regs.get .rdi, 96⟩ : Region) = _
    rw [inAddr]
    rfl
  have output : Quadratic.outputArea (Quadratic.layout child) = dst.area (layout c.cpu) := by
    change (⟨child.regs.get .rsi, 96⟩ : Region) = _
    rw [outAddr]
    rfl
  have sp : child.regs.get .rsp = c.cpu.regs.get .rsp - 352#64 := by
    rw [entry.sp]
    change c.cpu.regs.get .rsp - 344#64 - 8#64 = _
    rw [BitVec.sub_sub]
    rfl
  have safe := c.stackAvailable
  change 1512 ≤ _ at safe
  have endpoint := frame_base_end (c.cpu.regs.get .rsp) 352 (by omega)
  have narrowed_const (area : Region) (valid : area.Valid)
      (kind : ∀ p, area.Contains p → inverseConstants c.cpu p) : Readable area a := by
    refine ⟨valid, ?_⟩
    intro p inside
    obtain ⟨addr, grant⟩ := c.readConstants p (.inl (kind p inside))
    exact ⟨addr, grant, .inl (.inr (.inl (kind p inside)))⟩
  have under (p : Val) (sub : (Quadratic.scope accelerated b child).exclusive p) := nested_writable c entry p sub
  have narrow_code (i : Crypto.BlsFp2Inverse.X86_64.Image) :
      Crypto.Poly1305.X86_64.CodeAuthority (Quadratic.codeBytes accelerated i) (Quadratic.codeBase accelerated b i) a := by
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
    codeRights := narrow_code
    executeCode := fun i j fits => (narrow_code i).code j fits
    codeValid := fun i => c.codeValid (.inverse i)
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩
    canonicalCallee := canonical_inverse_callee c
    canonicalResume := ?_
    canonicalInversePower := canonical_image_base c (.inverse .power) (inverse_image_nonempty accelerated .power)
    canonicalPowerReturn := canonical_code c (.inverse .inverse) 35 (inverse_power_return_fits accelerated)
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
    readAddPool := narrowed_const _ c.inverseAddValid (fun p hit => .inr (.inr (.inr (.inl hit))))
    readNegPool := narrowed_const _ c.inverseNegateValid (fun p hit => .inr (.inr (.inr (.inr hit))))
    canonical := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    addMatch := ?_
    negMatch := ?_ }
  · intro site
    change canonical (b + BitVec.ofNat 64 (site.x86Offset + 5)) = true
    have inside := inverse_resume_fits accelerated site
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
    have aligned := c.inputAligned
    change (c.cpu.regs.get .rdi).toNat % 8 = 0 at aligned
    change (c.cpu.regs.get .rdi + 192#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · change (child.regs.get .rsi).toNat % 8 = 0
    rw [outAddr]
    have nonwrap := frame_base_end (c.cpu.regs.get .rsp) 344 (by omega)
    have aligned := c.stackAligned
    change (c.cpu.regs.get .rsp - 344#64 + 0#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [Quadratic.incomingReturn, link_slice entry]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1512; decide)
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
        (by decide) (by change 1160 + 8 ≤ 1512; decide) p ⟨stack, held⟩
  · intro p held
    obtain ⟨addr, right⟩ := read_operand c src (by decide) p (input ▸ held)
    exact ⟨addr, right, .inl (.inr (.inr (.inr held)))⟩
  · intro p held
    obtain ⟨addr, right⟩ := read_operand c dst (by decide) p (output ▸ held)
    exact ⟨addr, right, .inr (.inl held)⟩
  · intro p held
    obtain ⟨addr, right⟩ := write_operand c dst (by decide) p (output ▸ held)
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
      (read_constants c ctx _ c.exponentValid (by change 48 ≤ 48; decide) (fun p hit => .inl (.inl hit)))).trans c.exponentMatch
  · exact (congrArg Crypto.BlsFpNeg.Words.value
      (read_constants c ctx _ c.oneValid (by change 48 ≤ 48; decide) (fun p hit => .inl (.inr (.inl hit))))).trans c.oneMatch
  · apply Eq.trans _ c.poolMatch
    refine read_constants c ctx _ c.poolValid (by rw [pool_bytes]; decide) ?_
    intro p hit
    have upper : p.toNat < (Quadratic.pool accelerated b).base.toNat + 48 := hit.2
    exact .inl (.inr (.inr (.inl ⟨hit.1, by rw [pool_bytes]; exact Nat.lt_of_lt_of_le upper (Nat.add_le_add_left (by decide) _)⟩)))
  · exact (kept_word c ctx).trans c.inverseMatch
  · exact (read_constants c ctx _ c.inverseAddValid (Nat.le_refl 48) (fun _ hit => .inl (.inr (.inr (.inr (.inl hit)))))).trans c.inverseAddMatch
  · exact (read_constants c ctx _ c.inverseNegateValid (Nat.le_refl 48) (fun _ hit => .inl (.inr (.inr (.inr (.inr hit)))))).trans c.inverseNegateMatch

end Crypto.BlsG2Affine.X86_64
