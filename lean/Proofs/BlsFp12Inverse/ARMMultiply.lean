import Proofs.BlsFp12Inverse.ARMContext
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsFp6Mul.ARMTraceTail

namespace Crypto.BlsFp12Inverse.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.BlsFp12Mul.ARM64 (view view_sp view_reg view_scoped view_mem
  readFp6_view readWords_view code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

set_option maxRecDepth 20000 in
private theorem mul_text (base : Word) (i : BlsFp6Mul.ARM64.Image) :
    let p := i.program base
    let r := BlsFp6Mul.ARM64.imageRegion base i
    p.base = r.base ∧ p.code.length = r.bytes := by
  refine ⟨?_, ?_⟩
  · cases i <;> rfl
  · cases i <;>
      simp only [BlsFp6Mul.ARM64.Image.program, BlsFp6Mul.ARM64.imageRegion,
        BlsFp2Mul.ARM64.image, BlsFp2Mul.ARM64.codeRegion,
        BlsFp2Add.ARM64.program, BlsFp2Add.ARM64.imageRegion,
        BlsFp2Sub.ARM64.program, BlsFp2Sub.ARM64.imageRegion,
        BlsFp2MulNr.ARM64.Image.program, BlsFpAdd.ARM64.program, BlsFpSub.ARM64.program,
        Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt] <;> decide +kernel

private theorem mod16_sub (p delta : Word) (a : p.toNat % 16 = 0) (b : delta.toNat % 16 = 0) :
    (p - delta).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have hi := delta.isLt
  rw [show 2^64 - delta.toNat = 16 * (2^64 / 16 - delta.toNat / 16) by omega, Nat.add_mod, a]
  simp

private theorem align_mask (p : Word) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

private theorem address_of_target (l : Layout) (d : Destination) :
    (Pointer.target d).address l = l.address d.group d.index := rfl

private theorem address_of_source (l : Layout) (a : Operand) :
    (Pointer.source a).address l = l.address a.group a.index := rfl

private theorem child_stack (s : Arm64.State) : BlsFp6Mul.ARM64.stack s = childFrame s 1248 := rfl

theorem child_constants {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) :
    Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords s.mem (constants base).base 6) = BlsFpNeg.modulus ∧
    s.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse ∧
    Crypto.Kzg.FrMul.pack (BlsFp2Mul.ARM64.readWords s.mem (squared base).base 12) =
      BlsFpNeg.modulus * BlsFpNeg.modulus := by
  have valid : (BlsFp2Mul.ARM64.wordRegion (constants base).base 6).Valid := by
    have h := c.validConstants
    change (constants base).base.toNat + 56 ≤ 2^64 at h
    change (constants base).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← c.constantValues.modulusValue]
    apply congrArg Crypto.Kzg.FrMul.pack
    apply BlsFp2Mul.ARM64.readWords_of_cells _ _ valid
    intro p h
    apply ctx.constants p
    apply Or.inr ∘ Or.inl
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 56
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 48 at h
    exact ⟨h.1, by have := h.2; omega⟩
  · rw [← c.constantValues.inverseValue]
    apply read64_eq_of_cells _
    intro i
    apply ctx.constants _ ∘ Or.inr ∘ Or.inl
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.validConstants _ (by change 48 + i.val < 56; omega)
  · rw [← c.constantValues.squareValue]
    apply congrArg Crypto.Kzg.FrMul.pack
    apply BlsFp2Mul.ARM64.readWords_of_cells _ _ c.validSquare
    exact fun p h => ctx.constants p (.inr (.inr h))

theorem aliases (l : Layout) (v : l.Valid) (d : Destination) (a : Operand) :
    l.address d.group d.index = l.address a.group a.index ∨
      (l.field d.group d.index).Disjoint (l.field a.group a.index) := by
  by_cases group : d.group = a.group
  · by_cases index : d.index = a.index
    · exact .inl (by rw [group, index])
    · exact .inr (fields_disjoint v (.inr index))
  · exact .inr (fields_disjoint v (.inl group))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8500000 in
noncomputable def multiply_invocation {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (d : Destination) (a b : Operand) (here : Entered base c.cpu s ⟨d, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    BlsFp6Mul.ARM64.Invocation (multiplyBase base) := by
  let entry := multiplyBase base
  let area := BlsFp6Mul.ARM64.parameters entry s
  let child := view area s
  let l := layout c.cpu
  have valid := valid_layout c
  have stack : BlsFp6Mul.ARM64.stack child = childFrame s 1248 := child_stack s
  have dest : (BlsFp6Mul.ARM64.layout child).result = l.address d.group d.index :=
    (here.argument0 (.target d) rfl).trans (address_of_target l d)
  have lhs : (BlsFp6Mul.ARM64.layout child).left = l.address a.group a.index :=
    (here.argument1 (.source a) rfl).trans (address_of_source l a)
  have rhs : (BlsFp6Mul.ARM64.layout child).right = l.address b.group b.index :=
    (here.argument2 (.source b) rfl).trans (address_of_source l b)
  have aligned : child.sp.toNat % 16 = 0 := by
    have layoutAligned := work_aligned c here.pointers
    rw [Arm64.State.spAligned, beq_iff_eq] at layoutAligned
    have h := congrArg BitVec.toNat layoutAligned
    change s.sp.toNat &&& (2^4-1) = 0 at h
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h
  have within (p : Word) (h : (BlsFp6Mul.ARM64.stack child).Contains p) : l.child.Contains p :=
    child_frame_inside c here.pointers 1248 (by decide) (by decide) p (stack ▸ h)
  have except (p : Word) (h : (BlsFp6Mul.ARM64.stack child).Contains p) :
      (scope base c.cpu).exclusive p := .inr (child_inside c p (within p h))
  have apart (g : Group) (k : Fin 2) (p : Word)
      (h : (BlsFp6Mul.ARM64.stack child).Contains p ∧ (l.field g k).Contains p) : False :=
    valid.childApart g p ⟨within p h.1, field_inside valid g k p h.2⟩
  have fixed := child_constants c ctx
  have permitsOperand (p : Word)
      (input : (fullRegion (BlsFp6Mul.ARM64.layout child).left).Contains p ∨
        (fullRegion (BlsFp6Mul.ARM64.layout child).right).Contains p) : area.protected p := by
    by_cases output : (fullRegion (BlsFp6Mul.ARM64.layout child).result).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr (.inr ⟨input, output⟩)))
  have childFits : (BlsFp6Mul.ARM64.stack child).Valid := stack.symm ▸ child_frame_valid c here.pointers 1248 (by decide) (by decide)
  refine {
    cpu := child
    pc := here.pc
    live := here.live
    placed := ?_
    permissionScope := view_scoped area s.mem
    codeValid := fun j => c.validCode (.multiply j)
    stackValid := childFits
    leftValid := by rw [lhs]; exact field_valid valid a.group a.index
    rightValid := by rw [rhs]; exact field_valid valid b.group b.index
    resultValid := by rw [dest]; exact field_valid valid d.group d.index
    constantsValid := c.validConstants
    squaredValid := c.validSquare
    stackCode := ?_
    stackLeft := by rw [lhs]; exact apart a.group a.index
    stackRight := by rw [rhs]; exact apart b.group b.index
    stackResult := by rw [dest]; exact apart d.group d.index
    stackConstants := ?_
    stackSquared := ?_
    resultCode := by intro j; rw [dest]; exact fun p h => c.noCodeWrite p (writable c d p h.1) ⟨.multiply j, h.2⟩
    resultConstants := by rw [dest]; exact fun p h => c.noConstantWrite p (writable c d p h.1) (.inr (.inl h.2))
    resultSquared := by rw [dest]; exact fun p h => c.noConstantWrite p (writable c d p h.1) (.inr (.inr h.2))
    aliasLeft := by rw [dest, lhs]; exact aliases l valid d a
    aliasRight := by rw [dest, rhs]; exact aliases l valid d b
    leftCanonical := ?_
    rightCanonical := ?_
    modulusValue := ?_
    inverseValue := ?_
    squareValue := ?_
    readConstants := fun p held => restrict_byte_read (.inl (.inr (.inl held))) (ctx.read p (c.readConstants p (.inr (.inl held))))
    readSquared := fun p held => restrict_byte_read (.inl (.inr (.inr (.inl held)))) (ctx.read p (c.readConstants p (.inr (.inr held))))
    readLeft := ?_
    readRight := ?_
    readStack := ?_
    writeStack := ?_
    writeResult := ?_
    stackAligned := ?_
    saveAligned := align_mask _ (mod16_sub _ _ aligned (by decide))
    workAligned := mod16_sub _ _ aligned (by decide)
    leftAligned := by rw [lhs]; exact address_aligned c (.source a)
    rightAligned := by rw [rhs]; exact address_aligned c (.source b)
    resultAligned := by rw [dest]; exact address_aligned c (.target d)
    returnAligned := here.linkAligned
  }
  · intro j
    have physical : (j.program entry).CodeLoaded s.mem := ctx.loaded (.multiply j)
    apply code_view physical
    intro k hk
    apply Or.inl
    apply Or.inl
    refine ⟨j, ?_⟩
    obtain ⟨address, extent⟩ := mul_text entry j
    rw [address]
    exact caller_region_contains_offset _ (c.validCode (.multiply j)) _ (extent ▸ hk)
  · intro j
    exact fun p hit => c.noCodeWrite p (except p hit.1) ⟨.multiply j, hit.2⟩
  · exact fun p hit => c.noConstantWrite p (except p hit.1) (.inr (.inl hit.2))
  · exact fun p hit => c.noConstantWrite p (except p hit.1) (.inr (.inr hit.2))
  · have eq : readFp6 child.mem (BlsFp6Mul.ARM64.layout child).left =
        readFp6 s.mem (l.address a.group a.index) :=
      (readFp6_view area s.mem _).trans (congrArg (readFp6 s.mem) lhs)
    exact (congrArg (fun x : BlsFp6Neg.Coefficients => BlsFp6Mul.canonical x.bytes) eq).mpr ((decode_canonical (readFp6 s.mem (l.address a.group a.index))).mpr ca)
  · have eq : readFp6 child.mem (BlsFp6Mul.ARM64.layout child).right =
        readFp6 s.mem (l.address b.group b.index) :=
      (readFp6_view area s.mem _).trans (congrArg (readFp6 s.mem) rhs)
    exact (congrArg (fun x : BlsFp6Neg.Coefficients => BlsFp6Mul.canonical x.bytes) eq).mpr ((decode_canonical (readFp6 s.mem (l.address b.group b.index))).mpr cb)
  · exact (congrArg Crypto.Kzg.FrMul.pack (readWords_view area s.mem _ 6)).trans fixed.1
  · exact (restricted_read64 area s.mem _).trans fixed.2.1
  · exact (congrArg Crypto.Kzg.FrMul.pack (readWords_view area s.mem _ 12)).trans fixed.2.2
  · intro p hit
    exact restrict_byte_read (permitsOperand p (.inl hit)) (read_operand c ctx a p (show (fullRegion (l.address a.group a.index)).Contains p from lhs ▸ hit))
  · intro p hit
    exact restrict_byte_read (permitsOperand p (.inr hit)) (read_operand c ctx b p (show (fullRegion (l.address b.group b.index)).Contains p from rhs ▸ hit))
  · intro p hit
    exact restrict_byte_read (.inr (.inr hit)) (ctx.read p (c.readStack p (child_inside c p (within p hit))))
  · intro p hit
    exact restrict_byte_write (.inr hit) (ctx.write p (c.writeStack p (child_inside c p (within p hit))))
  · intro p hit
    exact restrict_byte_write (.inl hit) (write_destination c ctx d p (show (fullRegion (l.address d.group d.index)).Contains p from dest ▸ hit))
  · change (child.sp &&& 15#64 == 0#64) = true
    rw [align_mask _ aligned]
    rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
theorem multiply_execution {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat}
    (d : Destination) (a b : Operand) (here : Entered base c.cpu s ⟨d, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    let child := multiply_invocation c d a b here ctx ca cb
    ∃ out events nativeOut, ChildResult base c.cpu s out ⟨d, .multiply a b⟩ events ∧
      BlsFp6Mul.ARM64.Transcript (multiplyBase base) child.cpu nativeOut events := by
  let child := multiply_invocation c d a b here ctx ca cb
  let entry := multiplyBase base
  let sc := BlsFp6Mul.ARM64.parameters entry s
  let l := layout c.cpu
  have aligned : entry.toNat % 4 = 0 := (codeLoaded_iff.mp (child.placed .wrapper)).1
  obtain ⟨nativeOut, events, small, native, observed⟩ := BlsFp6Mul.ARM64.serial child aligned
  obtain ⟨out, path, same, frame⟩ := restore_linked_path (scope := sc) (embed_multiply small) s rfl
  have reg (r : Arm64.Reg) : nativeOut.readReg64 r = out.readReg64 r :=
    (congrArg (fun t : Arm64.State => t.readReg64 r) same).trans (view_reg _ _ _)
  have dest : (BlsFp6Mul.ARM64.layout child.cpu).result = l.address d.group d.index :=
    here.argument0 (.target d) rfl
  have lhs : (BlsFp6Mul.ARM64.layout child.cpu).left = l.address a.group a.index :=
    here.argument1 (.source a) rfl
  have rhs : (BlsFp6Mul.ARM64.layout child.cpu).right = l.address b.group b.index :=
    here.argument2 (.source b) rfl
  have platform : RegisterFrame (fun n => n == 18) s out := by
    refine ⟨?_, (congrArg Arm64.State.vregs same).symm.trans native.platform.2.1,
      (congrArg Arm64.State.fpsr same).symm.trans native.platform.2.2.1,
      (congrArg Arm64.State.tpidrEl0 same).symm.trans native.platform.2.2.2⟩
    intro r selected
    have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp selected)
    subst r
    exact (reg _).symm.trans native.platform.1
  have kept := BlsFp6Inverse.ARM64.register_frame_of_saved platform
    (fun i => (reg _).symm.trans (native.saved i))
  refine ⟨out, events, nativeOut, ⟨path, ⟨?_, ?_⟩, (congrArg Arm64.State.pc same).symm.trans native.returns,
    (congrArg Arm64.State.status same).symm.trans native.live,
    (congrArg Arm64.State.sp same).symm.trans native.stack, kept⟩, observed⟩
  · have value := native.value
    rw [dest, lhs, rhs, congrArg Arm64.State.mem same, view_mem, readFp6_view] at value
    change (readFp6 out.mem (l.address d.group d.index)).values =
      BlsFp6Mul.ethlibReference (readFp6 (restrictMem sc s.mem) (l.address a.group a.index)).bytes
        (readFp6 (restrictMem sc s.mem) (l.address b.group b.index)).bytes at value
    rw [readFp6_view, readFp6_view] at value
    exact value
  · intro p childAway resultAway
    apply frame p
    intro touched
    rcases touched with write | stack
    · apply resultAway
      change (fullRegion (l.address d.group d.index)).Contains p
      exact dest ▸ write
    · exact childAway (child_frame_inside c here.pointers 1248 (by decide) (by decide) p (child_stack s ▸ stack))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem multiply_pair {base : Word} (c e : Invocation base) {s t : Arm64.State} {offset : Nat}
    (d : Destination) (a b : Operand)
    (left : Entered base c.cpu s ⟨d, .multiply a b⟩ offset)
    (right : Entered base e.cpu t ⟨d, .multiply a b⟩ offset)
    (ctxL : Context base c.cpu s) (ctxR : Context base e.cpu t)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (ea : (coefficients (layout e.cpu) t.mem a.group a.index).canonical)
    (eb : (coefficients (layout e.cpu) t.mem b.group b.index).canonical)
    (sameLayout : layout c.cpu = layout e.cpu) (sameSP : s.sp = t.sp) :
    ∃ s' t' events, events.length ≤ BlsFp6Mul.ARM64.stepsBound ∧
      ChildResult base c.cpu s s' ⟨d, .multiply a b⟩ events ∧
      ChildResult base e.cpu t t' ⟨d, .multiply a b⟩ events := by
  obtain ⟨s', observationsS, nativeS, resultS, traceS⟩ := multiply_execution c d a b left ctxL ca cb
  obtain ⟨t', observationsT, nativeT, resultT, traceT⟩ := multiply_execution e d a b right ctxR ea eb
  have same : BlsFp6Mul.ARM64.SamePublic (multiply_invocation c d a b left ctxL ca cb).cpu
      (multiply_invocation e d a b right ctxR ea eb).cpu := by
    refine ⟨left.pc.trans right.pc.symm, sameSP, ?_, ?_, ?_, left.link.trans right.link.symm⟩
    · change s.readReg64 .x0 = t.readReg64 .x0
      rw [left.argument0 (.target d) rfl, right.argument0 (.target d) rfl, sameLayout]
    · change s.readReg64 .x1 = t.readReg64 .x1
      rw [left.argument1 (.source a) rfl, right.argument1 (.source a) rfl, sameLayout]
    · change s.readReg64 .x2 = t.readReg64 .x2
      rw [left.argument2 (.source b) rfl, right.argument2 (.source b) rfl, sameLayout]
  have shared := BlsFp6Mul.ARM64.transcript_public _ _ same traceS traceT
  exact ⟨s', t', observationsS, (BlsFp6Mul.ARM64.transcript_count traceS).le, resultS, shared.symm ▸ resultT⟩

end Crypto.BlsFp12Inverse.ARM64
