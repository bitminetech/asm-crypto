import Proofs.BlsG1Uncompress.ARMSignGeometry

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsG2Compress.ARM64 (field_code_view field_read_view field_write_view field_words_view)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

local notation "SignInvocation" => Crypto.BlsFpSignBit.ARM64.StandardCall.Invocation
local notation "signScope" => Crypto.BlsFpSignBit.ARM64.StandardCall.scope
local notation "signInput" => Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion
local notation "signStack" => Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion

noncomputable def signView (base : Address) (entry : State) : State :=
  view (signScope (signAt base) entry) entry

private theorem sign_scope_view (base : Address) (entry : State) :
    signScope (signAt base) (signView base entry) = signScope (signAt base) entry := rfl

private theorem folded_size (chunks : List (Array UInt8)) (initial : Array UInt8) :
    (chunks.foldl (· ++ ·) initial).size = chunks.foldl (fun n bytes => n + bytes.size) initial.size := by
  induction chunks generalizing initial with
  | nil => rfl
  | cons first rest ih => simp only [List.foldl_cons, ih, Array.size_append]

private theorem routine_size (base : Address) (chunks : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage chunks base).code.length =
      chunks.foldl (fun n bytes => n + bytes.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, folded_size]

set_option maxRecDepth 16000 in
private theorem sign_image_size (base : Address) (part : Crypto.BlsFpSignBit.ARM64.StandardCall.Image) :
    (imageAt base (.sign part)).code.length = (codeArea base (.sign part)).bytes := by
  cases part
  · exact (routine_size _ _).trans (by change _ = 164; decide +kernel)
  · exact (routine_size _ _).trans (by change _ = 92; decide +kernel)
  · exact (routine_size _ _).trans (by change _ = 1824; decide +kernel)

private theorem sign_image_base (base : Address) (part : Crypto.BlsFpSignBit.ARM64.StandardCall.Image) :
    (imageAt base (.sign part)).base = (codeArea base (.sign part)).base := by cases part <;> rfl

private theorem sign_loaded {base : Address} (c : Invocation base) {entry : State}
    (ctx : Context base c.cpu entry) (part : Crypto.BlsFpSignBit.ARM64.StandardCall.Image) :
    (imageAt base (.sign part)).CodeLoaded (signView base entry).mem := by
  apply field_code_view (ctx.loaded (.sign part))
  intro idx bounded
  rw [sign_image_base]
  have member := caller_region_contains_offset _ (c.validCode (.sign part)) idx
    (sign_image_size base part ▸ bounded)
  cases part
  · exact .inl (.inl member)
  · exact .inl (.inr (.inl member))
  · exact .inl (.inr (.inr (.inl member)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
noncomputable def signInvocationAt {base : Address} (c : Invocation base) (entry : State)
    (geometry : SignGeometry c.cpu entry) (ctx : Context base c.cpu entry)
    (live : entry.status = .Running) (pc : entry.pc = signAt base) (sp : entry.sp = workingStack c.cpu)
    (lr : entry.readReg64 .lr = base + BitVec.ofNat 64 (CallSite.sign.offset + 4))
    (canonical : (readWords entry.mem (yArea c.cpu).base).value < modulus) : SignInvocation (signAt base) := by
  let sm := signView base entry
  have inArea : signInput sm = yArea c.cpu := geometry.source
  have outArea : signOutput sm = signArea c.cpu := geometry.destination
  have frameArea : signStack sm = signFrame c.cpu := geometry.stack
  have inputLocal (p : Address) (h : (signInput sm).Contains p) : (frame c.cpu).Contains p := by
    rw [inArea] at h
    exact local_inside c 1184 48 (by decide) h
  have outputLocal (p : Address) (h : (signOutput sm).Contains p) : (frame c.cpu).Contains p := by
    rw [outArea] at h
    exact local_inside c 1328 8 (by decide) h
  have stackLocal (p : Address) (h : (signStack sm).Contains p) : (frame c.cpu).Contains p := by
    rw [frameArea] at h
    exact local_inside c 816 320 (by decide) h
  have noCode (part : Crypto.BlsFpSignBit.ARM64.StandardCall.Image) (p : Address)
      (localPoint : (frame c.cpu).Contains p) (codePoint : (codeArea base (.sign part)).Contains p) : False :=
    c.separated p (.inr localPoint) (.inr (.inl ⟨.sign part, codePoint⟩))
  have noLiteral (p : Address) (localPoint : (frame c.cpu).Contains p)
      (constant : (literalArea base .signModulus).Contains p) : False :=
    c.separated p (.inr localPoint) (.inr (.inr ⟨.signModulus, constant⟩))
  have noChildLiteral (p : Address) (localPoint : (frame c.cpu).Contains p)
      (constant : (literalArea base .signChildModulus).Contains p) : False :=
    c.separated p (.inr localPoint) (.inr (.inr ⟨.signChildModulus, constant⟩))
  have inputOutput : (signOutput sm).Disjoint (signInput sm) := by
    rw [outArea, inArea]
    exact fun p h => local_disjoint c 1184 48 1328 8 (by decide) (by decide) p h.symm
  have allowed := view_scoped (signScope (signAt base) entry) entry.mem
  refine {
    cpu := sm
    live := live
    pc := pc
    image := sign_loaded c ctx .wrapper
    canonicalImage := sign_loaded c ctx .canonical
    multiplyImage := sign_loaded c ctx .multiply
    returnAligned := ?_
    stackAligned := ?_
    outputAligned := by rw [outArea]; exact sign_out_aligned c
    inputAligned := by rw [inArea]; exact sign_y_aligned c
    constantAligned := c.alignedLiteral .signModulus
    childConstantAligned := c.alignedLiteral .signChildModulus
    codeValid := c.validCode (.sign .wrapper)
    canonicalValid := c.validCode (.sign .canonical)
    multiplyValid := c.validCode (.sign .multiply)
    constantsValid := c.validLiteral .signModulus
    childConstantsValid := c.validLiteral .signChildModulus
    stackValid := frameArea.symm ▸ local_valid c 816 320 (by decide)
    inputValid := inArea.symm ▸ local_valid c 1184 48 (by decide)
    outputValid := outArea.symm ▸ local_valid c 1328 8 (by decide)
    stackCode := fun p h => noCode .wrapper p (stackLocal p h.1) h.2
    stackCanonical := fun p h => noCode .canonical p (stackLocal p h.1) h.2
    stackMultiply := fun p h => noCode .multiply p (stackLocal p h.1) h.2
    stackConstants := fun p h => noLiteral p (stackLocal p h.1) h.2
    stackChildConstants := fun p h => noChildLiteral p (stackLocal p h.1) h.2
    stackInput := by rw [frameArea, inArea]; exact local_disjoint c 816 320 1184 48 (by decide) (by decide)
    stackOutput := by rw [frameArea, outArea]; exact local_disjoint c 816 320 1328 8 (by decide) (by decide)
    outputCode := fun p h => noCode .wrapper p (outputLocal p h.1) h.2
    outputCanonical := fun p h => noCode .canonical p (outputLocal p h.1) h.2
    outputMultiply := fun p h => noCode .multiply p (outputLocal p h.1) h.2
    outputConstants := fun p h => noLiteral p (outputLocal p h.1) h.2
    outputChildConstants := fun p h => noChildLiteral p (outputLocal p h.1) h.2
    readChildConstants := ?_
    readInput := ?_
    readConstants := ?_
    readStack := fun p held => field_read_view (.inr (.inl held)) (ctx.read p (c.readFrame p (stackLocal p held)))
    writeStack := fun p held => field_write_view (.inl held) (ctx.write p (c.writeFrame p (stackLocal p held)))
    writeOutput := fun p held => field_write_view (.inr held) (ctx.write p (c.writeFrame p (outputLocal p held)))
    outputInput := inputOutput
    inputCanonical := ?_
    constantsMatch := ?_
    inverseMatch := ?_
    childConstantsMatch := ?_
    childInverseMatch := ?_
    permissions := (sign_scope_view base entry).symm ▸ allowed }
  · change (entry.readReg64 .lr).toNat % 4 = 0
    rw [lr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
    decide
  · change (entry.sp &&& 15#64 == 0#64) = true
    rw [sp, working_aligned c]
    rfl
  · intro p held
    exact field_read_view (.inl (.inr (.inr (.inr (.inr (.inl held))))))
      (ctx.read p (c.readLiteral .signChildModulus p held))
  · intro p held
    exact field_read_view (.inl (.inr (.inr (.inr (.inr (.inr ⟨held, fun h => inputOutput p ⟨h, held⟩⟩))))))
      (ctx.read p (c.readFrame p (inputLocal p held)))
  · intro p held
    exact field_read_view (.inl (.inr (.inr (.inr (.inl held)))))
      (ctx.read p (c.readLiteral .signModulus p held))
  · change (readWords (signView base entry).mem (signInput sm).base).value < modulus
    rw [inArea, signView, view_mem, field_words_view]
    exact canonical
  · change readWords (signView base entry).mem (literalArea base .signModulus).base = _
    rw [signView, view_mem, field_words_view, ctx.literal_words c .signModulus (by change 48 ≤ 56; decide)]
    exact c.constants.directModulus .signModulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  · change (signView base entry).mem.read64 ((literalArea base .signModulus).base + 48#64) = _
    rw [signView, view_mem, restricted_read64, ctx.literal_word c .signModulus 48 (by change 56 ≤ 56; decide)]
    exact c.constants.mulInverse .signModulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · change readWords (signView base entry).mem (literalArea base .signChildModulus).base = _
    rw [signView, view_mem, field_words_view, ctx.literal_words c .signChildModulus (by change 48 ≤ 56; decide)]
    exact c.constants.directModulus .signChildModulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  · change (signView base entry).mem.read64 ((literalArea base .signChildModulus).base + 48#64) = _
    rw [signView, view_mem, restricted_read64, ctx.literal_word c .signChildModulus 48 (by change 56 ≤ 56; decide)]
    exact c.constants.mulInverse .signChildModulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

end Crypto.BlsG1Uncompress.ARM64
