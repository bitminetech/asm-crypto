import Proofs.BlsG1Affine.X86ChildFacts
import Proofs.BlsG1Affine.X86Field
import Proofs.BlsFpInverse.X86Paired
import Proofs.BlsFpInverse.X86StandardPaired

namespace Crypto.BlsG1Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs modulusAddress)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

abbrev FpImage := Crypto.BlsFpInverse.X86_64.Standard.Image
abbrev FpInvocation := Crypto.BlsFpInverse.X86_64.Standard.Invocation accelerated
abbrev fieldScope := Crypto.BlsFpInverse.X86_64.Standard.scope accelerated

def inverseSite : Site := ⟨.temporary 0, .inverse (.input 2)⟩

def inverseAuthority {base : Val} (c : Invocation base) (entry : Cpu) : Authority :=
  childAuthority c.authority (fieldScope (inverseBase c.cpu) entry)

private def inverseImage : FpImage → FieldImage
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

private theorem inverse_code_base (s : Cpu) (i : FpImage) :
    Crypto.BlsFpInverse.X86_64.Standard.imageBase accelerated (inverseBase s) i = (Image.field (inverseImage i)).address s := by
  cases i
  · exact (field_inverse_address s).symm
  · exact (field_power s).symm
  · exact (field_product s).symm

private theorem inverse_code_bytes (i : FpImage) :
    Crypto.BlsFpInverse.X86_64.Standard.imageInstructions accelerated i = (Image.field (inverseImage i)).bytes := by
  cases i <;> rfl

private theorem inverse_code_area (s : Cpu) (i : FpImage) :
    Crypto.BlsFpInverse.X86_64.Standard.codeArea accelerated (inverseBase s) i = (Image.field (inverseImage i)).region s := by
  unfold Crypto.BlsFpInverse.X86_64.Standard.codeArea accelerated Image.region
  rw [inverse_code_base, inverse_code_bytes]

private theorem inverse_input {start s : Cpu} {off} (entry : Entered start s inverseSite off) :
    Crypto.BlsFpInverse.X86_64.Standard.inputArea s = (Operand.input 2).area (layout start) := by
  unfold Crypto.BlsFpInverse.X86_64.Standard.inputArea
  rw [entry.arg0 (.input 2) rfl]
  rfl

private theorem inverse_output {start s : Cpu} {off} (entry : Entered start s inverseSite off) :
    Crypto.BlsFpInverse.X86_64.Standard.outputArea s = (Operand.temporary 0).area (layout start) := by
  unfold Crypto.BlsFpInverse.X86_64.Standard.outputArea
  rw [entry.arg1 (.temporary 0) rfl]
  rfl

private theorem inverse_frame {start s : Cpu} {off} (entry : Entered start s inverseSite off) :
    Crypto.BlsFpInverse.X86_64.Standard.frame s = regionSlice (frame start) 0 1000 := by
  unfold Crypto.BlsFpInverse.X86_64.Standard.frame Crypto.HMACSHA256.stackRegion
  rw [entry.sp]
  change (⟨start.regs.get .rsp - 200#64 - 8#64 - 1000#64, 1000⟩ : Region) =
    ⟨start.regs.get .rsp - 1208#64 + 0#64, 1000⟩
  rw [BitVec.add_zero, BitVec.sub_sub, BitVec.sub_sub]
  rfl

private theorem frame_child {base : Val} (c : Invocation base) {s : Cpu} {off}
    (entry : Entered c.cpu s inverseSite off) (p : Val)
    (hit : (Crypto.BlsFpInverse.X86_64.Standard.frame s).Contains p) : (layout c.cpu).child.Contains p := by
  rw [inverse_frame entry] at hit
  rw [child_slice]
  have same : regionSlice (frame c.cpu) 0 1000 = regionSlice (regionSlice (frame c.cpu) 0 1008) 0 1000 := by
    simp [regionSlice]
  rw [same] at hit
  exact regionSlice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1008 ≤ 1208; decide))
    (by decide : 0 + 1000 ≤ 1008) p hit

private theorem inverse_code_rights {base : Val} (c : Invocation base) (s : Cpu) (i : FpImage) :
    Crypto.Poly1305.X86_64.CodeAuthority (Crypto.BlsFpInverse.X86_64.Standard.imageInstructions accelerated i)
      (Crypto.BlsFpInverse.X86_64.Standard.imageBase accelerated (inverseBase c.cpu) i) (inverseAuthority c s) := by
  rw [inverse_code_base, inverse_code_bytes]
  have authority := c.codeRights (.field (inverseImage i))
  refine ⟨?_, fun p h => authority.separate p h.1 ∘ And.left⟩
  intro j fits
  obtain ⟨valid, execute⟩ := authority.code j fits
  refine ⟨valid, execute, .inl (.inl ⟨i, ?_⟩)⟩
  rw [inverse_code_area]
  exact caller_region_contains_offset _ (c.codeValid (.field (inverseImage i))) j fits

private theorem scoped_read {area : Region} {authority : Authority} {borrow : BorrowScope}
    (valid : area.Valid) (grant : Read area authority)
    (held : ∀ p, area.Contains p → borrow.protected p) : Readable area (childAuthority authority borrow) :=
  ⟨valid, fun p h => ⟨(grant p h).1, (grant p h).2, held p h⟩⟩

private theorem pool_size (fast : Bool) (base : Val) :
    (Crypto.BlsFpInverse.X86_64.Standard.poolArea fast base).bytes = 56 := by
  cases fast <;> rfl

theorem constant_fields {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s) :
    let origin := inverseBase c.cpu
    let exp := Crypto.BlsFpInverse.X86_64.Standard.exponentArea origin
    let one := Crypto.BlsFpInverse.X86_64.Standard.oneArea accelerated origin
    let pool := Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated origin
    readLimbs s.mem exp.base = readLimbs c.cpu.mem exp.base ∧
      readLimbs s.mem one.base = readLimbs c.cpu.mem one.base ∧
      readLimbs s.mem pool.base = readLimbs c.cpu.mem pool.base ∧
      s.mem.readSize .q (pool.base + 48#64) = c.cpu.mem.readSize .q (pool.base + 48#64) := by
  dsimp only
  refine ⟨Crypto.BlsFpInverse.X86_64.limbs_kept _ _ _ c.exponentValid (by change 48 ≤ 48; decide)
      (fun p h => byte_from_cells (ctx.constants p (.inl h))),
    Crypto.BlsFpInverse.X86_64.limbs_kept _ _ _ c.oneValid (by change 48 ≤ 48; decide)
      (fun p h => byte_from_cells (ctx.constants p (.inr (.inl h)))),
    Crypto.BlsFpInverse.X86_64.limbs_kept _ _ _ c.poolValid (by rw [pool_size]; decide)
      (fun p h => byte_from_cells (ctx.constants p (.inr (.inr h)))), ?_⟩
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  exact ctx.constants _ (.inr (.inr (caller_region_contains_offset _ c.poolValid _
    (by rw [pool_size]; have := j.isLt; omega))))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
noncomputable def inverse_invocation {base : Val} (c : Invocation base) {s : Cpu} {off}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c.cpu s) (member : (inverseSite, off) ∈ stages)
    (valid : reduced (read (layout c.cpu) s.mem (.input 2))) : FpInvocation (inverseBase c.cpu) := by
  let layoutOk := valid_layout c
  let origin := inverseBase c.cpu
  have src := inverse_input entry
  have dst := inverse_output entry
  have stack := inverse_frame entry
  have link := link_slice entry
  have stable := constant_fields c ctx
  have destApart : (Crypto.BlsFpInverse.X86_64.Standard.outputArea s).Disjoint (Crypto.BlsFpInverse.X86_64.Standard.inputArea s) := by
    rw [src, dst]
    exact Operand.disjoint layoutOk (by decide)
  have stackInside (p : Val) (hit : (Crypto.BlsFpInverse.X86_64.Standard.frame s).Contains p) :=
    child_inside c p (frame_child c entry p hit)
  have inputHeld (p : Val) (hit : (Crypto.BlsFpInverse.X86_64.Standard.inputArea s).Contains p) :
      (fieldScope origin s).protected p := by
    left
    right
    right
    right
    right
    right
    exact ⟨hit, fun h => destApart p ⟨h, hit⟩⟩
  have codeCanonical (i : FpImage) (j : Nat)
      (fits : j < byteLength (Crypto.BlsFpInverse.X86_64.Standard.imageInstructions accelerated i)) :
      canonical (Crypto.BlsFpInverse.X86_64.Standard.imageBase accelerated origin i + BitVec.ofNat 64 j) = true :=
    ((inverse_code_rights c s i).code j fits).1
  have stackAvailable : 1000 ≤ (s.regs.get .rsp).toNat := by
    rw [entry.sp, show (layout c.cpu).workBase = c.cpu.regs.get .rsp - 200#64 from rfl, BitVec.sub_sub]
    have enough := c.stackAvailable
    change 1208 ≤ _ at enough
    have endFrame := frame_base_end (c.cpu.regs.get .rsp) 208 (by omega)
    change 1000 ≤ (c.cpu.regs.get .rsp - 208#64).toNat
    omega
  refine {
    cpu := s
    authority := inverseAuthority c s
    pc := entry.pc
    active := entry.live
    loaded := fun i => by rw [inverse_code_base, inverse_code_bytes]; exact ctx.mapped _
    codeRights := inverse_code_rights c s
    codeValid := fun i => (inverse_code_area c.cpu i).symm ▸ c.codeValid (.field (inverseImage i))
    canonicalPower := ?_
    canonicalMultiply := ?_
    canonicalAfterPow := codeCanonical .inverse 35 (by cases accelerated <;> decide +kernel)
    canonicalReturn := continuation_canonical c entry member
    stackAvailable := stackAvailable
    stackAligned := nested_stack_aligned c entry
    input := scoped_read (src.symm ▸ Operand.valid layoutOk (.input 2))
      (fun p h => read_operand c (.input 2) (by decide) p (src ▸ h)) inputHeld
    returnSlot := scoped_read ?_ (fun p h => c.readStack p (child_inside c p (link_inside entry p h)))
      (fun _ h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    literal := scoped_read c.exponentValid (fun p h => c.readConstants p (.inl h))
      (fun _ h => .inl (.inr (.inl h)))
    montgomeryOne := scoped_read c.oneValid (fun p h => c.readConstants p (.inr (.inl h)))
      (fun _ h => .inl (.inr (.inr (.inl h))))
    constants := scoped_read c.poolValid (fun p h => c.readConstants p (.inr (.inr h)))
      (fun _ h => .inl (.inr (.inr (.inr (.inl h)))))
    stackRead := fun p h => let access := c.readStack p (stackInside p h); ⟨access.1, access.2, .inr (.inl h)⟩
    stackWrite := fun p h => let access := c.writeStack p (stackInside p h); ⟨access.1, access.2, .inl h⟩
    outputValid := dst.symm ▸ Operand.valid layoutOk (.temporary 0)
    outputWrite := fun p h =>
      let access := write_operand c (.temporary 0) (by decide) p (dst ▸ h)
      ⟨access.1, access.2, .inr h⟩
    disjoint := destApart
    stackInput := ?_
    stackOutput := ?_
    exclusiveShared := ?_
    inputAligned := ?_
    outputAligned := ?_
    exponentAligned := c.exponentAligned
    poolAligned := c.poolAligned
    inputReduced := by unfold Crypto.BlsFpInverse.X86_64.Standard.inputValue; rw [src]; exact valid
    exponentMatch := (congrArg Crypto.BlsFpNeg.Words.value stable.1).trans c.exponentMatch
    oneMatch := (congrArg Crypto.BlsFpNeg.Words.value stable.2.1).trans c.oneMatch
    poolMatch := ?_
    inverseMatch := ?_
    permissions := child_scoped _ _ }
  · simpa only [Crypto.BlsFpInverse.X86_64.Standard.imageBase, BitVec.add_zero] using codeCanonical .power 0 (by cases accelerated <;> decide +kernel)
  · simpa only [Crypto.BlsFpInverse.X86_64.Standard.imageBase, BitVec.add_zero] using codeCanonical .multiply 0 (by cases accelerated <;> decide +kernel)
  · change (⟨s.regs.get .rsp, 8⟩ : Region).Valid
    rw [link]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1208; decide)
  · intro p h
    exact Operand.outsideChild layoutOk (src ▸ h.2) (frame_child c entry p h.1)
  · intro p h
    exact Operand.outsideChild layoutOk (dst ▸ h.2) (frame_child c entry p h.1)
  · intro p writes overlap
    have owner : (scope c.cpu).exclusive p := writes.elim (fun h => .inr (stackInside p h))
      (fun h => output_exclusive c (.temporary 0) (by decide) p (dst ▸ h))
    rcases overlap with code | exponent | one | modulus | returnAddress
    · obtain ⟨i, hit⟩ := code
      exact c.separated p owner (.inl ⟨.field (inverseImage i), inverse_code_area c.cpu i ▸ hit⟩)
    · exact c.separated p owner (.inr (.inl (.inl exponent)))
    · exact c.separated p owner (.inr (.inl (.inr (.inl one))))
    · exact c.separated p owner (.inr (.inl (.inr (.inr modulus))))
    · rcases writes with scratch | output
      · exact regionSlices_disjoint _ 0 1000 1000 8 (frame_valid c) (by decide)
          (by change 1000 + 8 ≤ 1208; decide) p ⟨stack ▸ scratch, link ▸ returnAddress⟩
      · exact Operand.outsideChild layoutOk (dst ▸ output) (link_inside entry p returnAddress)
  · rw [src]; exact operand_aligned c (.input 2)
  · rw [dst]; exact operand_aligned c (.temporary 0)
  · have value := stable.2.2.1.trans c.poolMatch
    change readLimbs s.mem (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated origin).base = _ at value
    revert value
    generalize accelerated = fast
    cases fast <;> intro value <;> exact value
  · have value := stable.2.2.2.trans c.inverseMatch
    change s.mem.readSize .q ((Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated origin).base + 48#64) = _ at value
    revert value
    generalize accelerated = fast
    cases fast <;> intro value
    · unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact value
    · unfold Crypto.BlsFpMul.X86_64.ADX.constantWord
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact value

theorem inverse_cpu {base : Val} (c : Invocation base) {s : Cpu} {off}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c.cpu s) (member : (inverseSite, off) ∈ stages)
    (valid : reduced (read (layout c.cpu) s.mem (.input 2))) :
    (inverse_invocation c entry ctx member valid).cpu = s := rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
private theorem inverse_result {base : Val} (c : Invocation base) {s t : Cpu} {off events}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c.cpu s) (member : (inverseSite, off) ∈ stages)
    (valid : reduced (read (layout c.cpu) s.mem (.input 2)))
    (native : Crypto.BlsFpInverse.X86_64.Standard.Native (inverse_invocation c entry ctx member valid) s events t)
    (result : Crypto.BlsFpInverse.X86_64.Standard.SerialResult (inverse_invocation c entry ctx member valid) t) :
    ChildResult c s t inverseSite events := by
  have cpu := inverse_cpu c entry ctx member valid
  have dst := inverse_output entry
  have src := inverse_input entry
  have outside (p : Val) (away : ¬(layout c.cpu).child.Contains p)
      (unwritten : ¬(inverseSite.output.area (layout c.cpu)).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    apply congrArg (fun value => some (none, value))
    have stable := result.frame p
    rw [cpu] at stable
    exact stable (fun hit => away (frame_child c entry p hit)) (fun hit => unwritten (dst ▸ hit))
  have broaden : LinkedReplay (fieldFamily c.cpu) c.authority s events t :=
    field_widen (field_inverse_path native)
  have path : Path c.cpu c.authority s events t := by
    simpa only [List.append_nil] using Path.field broaden (.nil _)
  have context := ctx.advance (c := c) (fun p held => outside p
    (fun child => held (.inr (child_inside c p child)))
    (fun writes => held (output_exclusive c (.temporary 0) (by decide) p writes)))
  refine ⟨path, context, ⟨?_, fun op apart => preserved_read (valid_layout c) apart.symm outside⟩, outside,
    result.pc, result.stack, result.preserved, result.live⟩
  have value := result.value
  rw [cpu] at value
  unfold Crypto.BlsFpInverse.X86_64.Standard.inverseValue Crypto.BlsFpInverse.X86_64.Standard.inputValue at value
  rw [dst, src] at value
  exact value

private theorem inverse_pair_across {a b : Val} (eq : a = b) (left : FpInvocation a) (right : FpInvocation b)
    (agreement : left.cpu.regs.get .rsp = right.cpu.regs.get .rsp ∧
      (Crypto.BlsFpInverse.X86_64.Standard.inputArea left.cpu).base = (Crypto.BlsFpInverse.X86_64.Standard.inputArea right.cpu).base ∧
      (Crypto.BlsFpInverse.X86_64.Standard.outputArea left.cpu).base = (Crypto.BlsFpInverse.X86_64.Standard.outputArea right.cpu).base ∧
      left.cpu.mem.readSize .q (left.cpu.regs.get .rsp) = right.cpu.mem.readSize .q (right.cpu.regs.get .rsp)) :
    ∃ x y trace, trace.length ≤ Crypto.BlsFpInverse.X86_64.Standard.instructionBound ∧
      Crypto.BlsFpInverse.X86_64.Standard.Native left left.cpu trace x ∧
      Crypto.BlsFpInverse.X86_64.Standard.Native right right.cpu trace y ∧
      Crypto.BlsFpInverse.X86_64.Standard.SerialResult left x ∧ Crypto.BlsFpInverse.X86_64.Standard.SerialResult right y := by
  cases eq
  exact Crypto.BlsFpInverse.X86_64.Standard.paired ⟨agreement.1, agreement.2.1, agreement.2.2.1, agreement.2.2.2⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem inverse_pair {base : Val} (c d : Invocation base) {s t : Cpu} {off}
    (left : Entered c.cpu s inverseSite off) (right : Entered d.cpu t inverseSite off)
    (ctxL : Context c.cpu s) (ctxR : Context d.cpu t) (member : (inverseSite, off) ∈ stages)
    (canonL : reduced (read (layout c.cpu) s.mem (.input 2)))
    (canonR : reduced (read (layout d.cpu) t.mem (.input 2)))
    (shared : layout c.cpu = layout d.cpu) :
    ∃ x y trace, trace.length ≤ Crypto.BlsFpInverse.X86_64.Standard.instructionBound ∧
      ChildResult c s x inverseSite trace ∧ ChildResult d t y inverseSite trace := by
  let a := inverse_invocation c left ctxL member canonL
  let b := inverse_invocation d right ctxR member canonR
  have pc := c.pc.trans d.pc.symm
  have eq : inverseBase c.cpu = inverseBase d.cpu := by unfold inverseBase; rw [pc]
  have stack : s.regs.get .rsp = t.regs.get .rsp := by rw [left.sp, right.sp, shared]
  have src : (Crypto.BlsFpInverse.X86_64.Standard.inputArea s).base = (Crypto.BlsFpInverse.X86_64.Standard.inputArea t).base := by
    rw [inverse_input left, inverse_input right, shared]
  have dst : (Crypto.BlsFpInverse.X86_64.Standard.outputArea s).base = (Crypto.BlsFpInverse.X86_64.Standard.outputArea t).base := by
    rw [inverse_output left, inverse_output right, shared]
  have link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp) := by
    rw [left.continuation, right.continuation, pc]
  obtain ⟨x, y, trace, bound, runL, runR, resultL, resultR⟩ :=
    inverse_pair_across eq a b ⟨stack, src, dst, link⟩
  exact ⟨x, y, trace, bound, inverse_result c left ctxL member canonL runL resultL,
    inverse_result d right ctxR member canonR runR resultR⟩

end Crypto.BlsG1Affine.X86_64
