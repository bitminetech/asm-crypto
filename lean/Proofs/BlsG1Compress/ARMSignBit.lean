import Proofs.BlsG1Compress.ARMToBytes

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_sp view_pc view_live view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

local notation "SignInv" => Crypto.BlsFpSignBit.ARM64.StandardCall.Invocation
local notation "signScope" => Crypto.BlsFpSignBit.ARM64.StandardCall.scope
local notation "signIn" => Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion
local notation "signOut" => Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion
local notation "signFrame" => Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion

noncomputable def signBitView (base : Address) (s : State) : State :=
  let entry := entered .signBit s
  view (signScope (Callee.signBit.base base) entry) entry

private theorem sign_image_loaded {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu (entered .signBit s)) (i : SignImage) :
    (imageAt base (.signBit i)).CodeLoaded (signBitView base s).mem := by
  apply field_code_view (ctx.loaded (.signBit i))
  intro k fits
  rw [sign_image_base]
  have inside := caller_region_contains_offset _ (c.validCode (.signBit i)) k (sign_image_size base i ▸ fits)
  cases i
  · exact .inl (.inl inside)
  · exact .inl (.inr (.inl inside))
  · exact .inl (.inr (.inr (.inl inside)))

set_option maxRecDepth 85000 in
set_option maxHeartbeats 9000000 in
noncomputable def signBitInvocation {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 116) (ctx : Context base c.cpu (entered .signBit s))
    (canonical : (readWords s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus) :
    SignInv (Callee.signBit.base base) := by
  let entry := entered .signBit s
  let addr := Callee.signBit.base base
  let narrowed := signScope addr entry
  have dispatch := entered_effect .signBit base s cur.pc
  have stack : entry.sp = c.cpu.sp - 208#64 := dispatch.stack.trans cur.stack
  have src : signIn entry = affineY c.cpu := by
    as_aux_lemma =>
      change (⟨entry.readReg64 .x0, 48⟩ : Region) = _
      rw [dispatch.first]
      change (⟨s.sp + 48#64, 48⟩ : Region) = _
      rw [cur.stack, affine_y_eq]
  have dst : signOut entry = signArea c.cpu := by
    as_aux_lemma =>
      change (⟨entry.readReg64 .x1, 8⟩ : Region) = _
      rw [dispatch.second]
      change (⟨s.sp + 96#64, 8⟩ : Region) = _
      rw [cur.stack, sign_area_eq]
  have extra : signFrame entry = regionSlice (frame c.cpu) 960 320 := by
    as_aux_lemma =>
      change (⟨entry.sp - 320#64, 320⟩ : Region) = _
      rw [stack, BitVec.sub_sub, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
      rfl
  have cpuSrc : signIn (signBitView base s) = signIn entry := by
    as_aux_lemma =>
      change (⟨(signBitView base s).readReg64 .x0, 48⟩ : Region) = _
      rw [show (signBitView base s).readReg64 .x0 = entry.readReg64 .x0 from view_reg _ _ _]
      rfl
  have cpuDst : signOut (signBitView base s) = signOut entry := by
    as_aux_lemma =>
      change (⟨(signBitView base s).readReg64 .x1, 8⟩ : Region) = _
      rw [show (signBitView base s).readReg64 .x1 = entry.readReg64 .x1 from view_reg _ _ _]
      rfl
  have cpuFrame : signFrame (signBitView base s) = signFrame entry := rfl
  have stackInside (p : Address) (held : (signFrame (signBitView base s)).Contains p) : (frame c.cpu).Contains p := by
    as_aux_lemma =>
      rw [cpuFrame, extra] at held
      exact regionSlice_inside _ _ _ (frame_valid c) (by change 960+320 ≤ 1488; decide) p held
  have inputInside (p : Address) (held : (signIn (signBitView base s)).Contains p) : (frame c.cpu).Contains p := by
    as_aux_lemma =>
      rw [cpuSrc, src] at held
      exact regionSlice_inside _ _ _ (frame_valid c) (by change 1328+48 ≤ 1488; decide) p held
  have outputInside (p : Address) (held : (signOut (signBitView base s)).Contains p) : (frame c.cpu).Contains p := by
    rw [cpuDst, dst] at held
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 1376+8 ≤ 1488; decide) p held
  have outputInput : (signOut (signBitView base s)).Disjoint (signIn (signBitView base s)) := by
    rw [cpuDst, dst, cpuSrc, src]
    intro p both
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 1328+48 ≤ 1376) (by change 1376+8 ≤ 1488; decide) p both.symm
  have pool : Crypto.BlsFpSignBit.ARM64.StandardCall.childConstantsRegion addr = modulusArea base := sign_pool_eq base
  have fromPool (p : Address)
      (held : (Crypto.BlsFpSignBit.ARM64.StandardCall.childConstantsRegion addr).Contains p) :
      poolMember base p :=
    .inl (.inr (.inr (Eq.mp (congrArg (fun r : Region => r.Contains p) pool) held)))
  have constants := affine_constants_stable ctx c.affineConstants
  have noStackCode (i : SignImage) : (signFrame (signBitView base s)).Disjoint (Image.area base (.signBit i)) := by
    as_aux_lemma =>
      intro p ⟨inStack, inCode⟩
      exact c.noCodeWrite p (.inr (stackInside p inStack)) ⟨.signBit i, inCode⟩
  have noOutCode (i : SignImage) : (signOut (signBitView base s)).Disjoint (Image.area base (.signBit i)) := by
    as_aux_lemma =>
      intro p ⟨inOut, inCode⟩
      exact c.noCodeWrite p (.inr (outputInside p inOut)) ⟨.signBit i, inCode⟩
  have alignedWork := Crypto.BlsFpSignBit.ARM64.StandardCall.stack_aligned_sub c.cpu.sp 208#64 (eq_of_beq c.alignedSP) (by decide)
  refine {
    cpu := (signBitView base s)
    live := dispatch.live.trans cur.live
    pc := dispatch.pc
    image := sign_image_loaded c ctx .wrapper
    canonicalImage := sign_image_loaded c ctx .canonical
    multiplyImage := sign_image_loaded c ctx .multiply
    returnAligned := ?_
    stackAligned := ?_
    outputAligned := ?_
    inputAligned := ?_
    constantAligned := c.signLiteralAligned
    childConstantAligned := pool.symm ▸ constants.modulusAligned
    codeValid := c.validCode (.signBit .wrapper)
    canonicalValid := c.validCode (.signBit .canonical)
    multiplyValid := c.validCode (.signBit .multiply)
    constantsValid := c.signLiteralValid
    childConstantsValid := pool.symm ▸ constants.modulusValid
    stackValid := (cpuFrame.trans extra).symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 960+320 ≤ 1488; decide)
    inputValid := (cpuSrc.trans src).symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1328+48 ≤ 1488; decide)
    outputValid := (cpuDst.trans dst).symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1376+8 ≤ 1488; decide)
    stackCode := noStackCode .wrapper
    stackCanonical := noStackCode .canonical
    stackMultiply := noStackCode .multiply
    stackChildConstants := fun p both => c.noConstantWrite p (.inr (stackInside p both.1))
      (fromPool p both.2)
    stackConstants := fun p both => c.noConstantWrite p (.inr (stackInside p both.1)) (.inr (.inr both.2))
    stackInput := ?_
    stackOutput := ?_
    outputCode := noOutCode .wrapper
    outputCanonical := noOutCode .canonical
    outputMultiply := noOutCode .multiply
    outputChildConstants := fun p both => c.noConstantWrite p (.inr (outputInside p both.1))
      (fromPool p both.2)
    outputConstants := fun p both => c.noConstantWrite p (.inr (outputInside p both.1)) (.inr (.inr both.2))
    readChildConstants := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inr (.inl held))))))
      (ctx.read p (c.readConstants p (fromPool p held)))
    readInput := ?_
    readConstants := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inl held)))))
      (ctx.read p (c.readConstants p (.inr (.inr held))))
    readStack := fun p held => field_read_view (.inr (.inl (cpuFrame ▸ held))) (ctx.read p (c.readFrame p (stackInside p held)))
    writeStack := fun p held => field_write_view (.inl (cpuFrame ▸ held)) (ctx.write p (c.writeFrame p (stackInside p held)))
    writeOutput := fun p held => field_write_view (.inr (cpuDst ▸ held)) (ctx.write p (c.writeFrame p (outputInside p held)))
    outputInput := outputInput
    inputCanonical := ?_
    constantsMatch := ?_
    inverseMatch := ?_
    childConstantsMatch := ?_
    childInverseMatch := ?_ }
  · as_aux_lemma =>
      change ((signBitView base s).readReg64 .lr).toNat % 4 = 0
      rw [signBitView, view_reg, dispatch.link]
      change (base + 128#64).toNat % 4 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
      decide
  · as_aux_lemma =>
      change (signBitView base s).spAligned = true
      rw [State.spAligned, signBitView, view_sp, stack, alignedWork]
      decide
  · as_aux_lemma =>
      change (signOut (signBitView base s)).base.toNat % 8 = 0
      rw [cpuDst, dst, sign_area_eq]
      have h := congrArg BitVec.toNat alignedWork
      change (c.cpu.sp - 208#64).toNat &&& (2^4-1) = 0 at h
      rw [Nat.and_two_pow_sub_one_eq_mod] at h
      have low : (c.cpu.sp - 208#64).toNat % 8 = 0 := by omega
      change (c.cpu.sp - 208#64 + 96#64).toNat % 8 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, low]
      decide
  · as_aux_lemma =>
      change (signIn (signBitView base s)).base.toNat % 8 = 0
      rw [cpuSrc, src, affine_y_eq]
      have h := congrArg BitVec.toNat alignedWork
      change (c.cpu.sp - 208#64).toNat &&& (2^4-1) = 0 at h
      rw [Nat.and_two_pow_sub_one_eq_mod] at h
      have low : (c.cpu.sp - 208#64).toNat % 8 = 0 := by omega
      change (c.cpu.sp - 208#64 + 48#64).toNat % 8 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, low]
      decide
  · as_aux_lemma =>
      rw [cpuFrame, extra, cpuSrc, src]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide : 960+320 ≤ 1328) (by change 1328+48 ≤ 1488; decide)
  · as_aux_lemma =>
      rw [cpuFrame, extra, cpuDst, dst]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide : 960+320 ≤ 1376) (by change 1376+8 ≤ 1488; decide)
  · as_aux_lemma =>
      intro p held
      have away : ¬(signOut entry).Contains p :=
        fun both => outputInput p ⟨cpuDst.symm ▸ both, held⟩
      have accessible : narrowed.protected p := .inl (.inr (.inr (.inr (.inr (.inr ⟨cpuSrc ▸ held, away⟩)))))
      exact field_read_view accessible (ctx.read p (c.readFrame p (inputInside p held)))
  · as_aux_lemma =>
      change (readWords (signBitView base s).mem (signIn (signBitView base s)).base).value < _
      rw [cpuSrc, src, signBitView, view_mem, field_words_view, dispatch.memory]
      exact canonical
  · as_aux_lemma =>
      change readWords (signBitView base s).mem (signLiteral base).base = _
      rw [signBitView, view_mem, field_words_view]
      have fits : (⟨(signLiteral base).base, 48⟩ : Region).Valid := by
        have all := c.signLiteralValid
        change (signLiteral base).base.toNat + 56 ≤ 2^64 at all
        change (signLiteral base).base.toNat + 48 ≤ 2^64
        omega
      have stable := Crypto.BlsFp2Mul.read_field_agree (signLiteral base).base fits
        (fun p held => ctx.literals p (.inr (.inr ⟨held.1, by
          have upper := held.2
          change p.toNat < (signLiteral base).base.toNat + 48 at upper
          change p.toNat < (signLiteral base).base.toNat + 56
          omega⟩)))
      exact stable.trans c.signModulus
  · as_aux_lemma =>
      change (signBitView base s).mem.read64 ((signLiteral base).base + 48#64) = _
      rw [signBitView, view_mem, restricted_read64]
      refine Eq.trans (read64_eq_of_cells _ ?_) c.signInverse
      intro i
      apply ctx.literals _ ∘ Or.inr ∘ Or.inr
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.signLiteralValid _ (by
        change 48 + i.val < 56
        have := i.isLt
        omega)
  · as_aux_lemma =>
      change readWords (signBitView base s).mem (Crypto.BlsFpSignBit.ARM64.StandardCall.childConstantsRegion addr).base = _
      rw [signBitView, view_mem, field_words_view, pool]
      exact constants.modulusValue
  · as_aux_lemma =>
      change (signBitView base s).mem.read64 ((Crypto.BlsFpSignBit.ARM64.StandardCall.childConstantsRegion addr).base + 48#64) = _
      rw [signBitView, view_mem, restricted_read64, pool]
      exact constants.inverseValue

private theorem sign_cpu {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 116) (ctx : Context base c.cpu (entered .signBit s)) (canonical) :
    (signBitInvocation c cur ctx canonical).cpu = signBitView base s := rfl

structure AfterSign (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 128
  platform : Platform before out
  infinity : out.readReg64 .x21 = before.readReg64 .x21
  sign : out.mem.read64 (signArea origin).base = BitVec.ofNat 64
    (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point origin)).toAffine.2).toNat
  unchanged : ∀ p, ¬(regionSlice (frame origin) 960 320).Contains p → ¬(signArea origin).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8500000 in
private theorem sign_restore {base : Address} (c : Invocation base) {s t : State} {events}
    (before : Cursor base c.cpu s 116) (ctx : Context base c.cpu (entered .signBit s))
    (canonical : (readWords s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (matching : Crypto.BlsFpSignBit.reference (readWords s.mem (affineY c.cpu).base).bytes = BitVec.ofNat 64
      (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.2).toNat)
    (walk : Crypto.ARM64.Linked.LinkedExecution (Crypto.BlsFpSignBit.ARM64.StandardCall.imageAt (Callee.signBit.base base))
      (signBitInvocation c before ctx canonical).cpu events t)
    (verdict : Crypto.BlsFpSignBit.ARM64.StandardCall.Result (signBitInvocation c before ctx canonical) t) :
    ∃ out, Crypto.ARM64.Linked.LinkedExecution (imageAt base) (entered .signBit s) events out ∧
      AfterSign base c.cpu s out := by
  let entry := entered .signBit s
  let narrowed := signScope (Callee.signBit.base base) entry
  let invoked := signBitInvocation c before ctx canonical
  have dispatch := entered_effect .signBit base s before.pc
  have same := sign_cpu c before ctx canonical
  obtain ⟨out, run, projected, outside⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path walk entry same
  have keep (i : Fin 13) := congrFun verdict.abi.nonvolatile i
  have preserved (reg : Arm64.Reg) (i : Fin 13) (number : reg = .gpr (BitVec.ofNat 5 (18 + Fin.val i))) :
      out.readReg64 reg = entry.readReg64 reg := by
    have h := keep i
    rw [projected, same] at h
    change (view narrowed out).readReg64 (.gpr (BitVec.ofNat 5 (18 + Fin.val i))) =
      (view narrowed entry).readReg64 (.gpr (BitVec.ofNat 5 (18 + Fin.val i))) at h
    rw [view_reg, view_reg] at h
    rw [number]
    exact h
  have dst : (signOut entry).base = (signArea c.cpu).base := by
    change entry.readReg64 .x1 = _
    rw [dispatch.second]
    change s.sp + 96#64 = _
    rw [before.stack, sign_area_eq]
  have src : (signIn entry).base = (affineY c.cpu).base := by
    change entry.readReg64 .x0 = _
    rw [dispatch.first]
    change s.sp + 48#64 = _
    rw [before.stack, affine_y_eq]
  have smallDst : (signOut invoked.cpu).base = (signArea c.cpu).base := by
    change invoked.cpu.readReg64 .x1 = _
    rw [same, signBitView, view_reg]
    exact dst
  have smallSrc : (signIn invoked.cpu).base = (affineY c.cpu).base := by
    change invoked.cpu.readReg64 .x0 = _
    rw [same, signBitView, view_reg]
    exact src
  have memStack : signFrame entry = regionSlice (frame c.cpu) 960 320 := by
    change (⟨entry.sp - 320#64, 320⟩ : Region) = _
    rw [dispatch.stack, before.stack, BitVec.sub_sub, frame,
      Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have memOut : signOut entry = signArea c.cpu := by
    change (⟨(signOut entry).base, 8⟩ : Region) = ⟨(signArea c.cpu).base, 8⟩
    rw [dst]
  have answer := verdict.value
  change t.mem.read64 (signOut invoked.cpu).base =
    Crypto.BlsFpSignBit.reference (readWords invoked.cpu.mem (signIn invoked.cpu).base).bytes at answer
  rw [smallDst, smallSrc, projected, view_mem, restricted_read64, same, signBitView, view_mem,
    field_words_view, dispatch.memory] at answer
  have kept : Platform entry out := by
    have h := platform_of_abi verdict.abi
    rw [projected, same] at h
    exact platform_of_view narrowed h
  refine ⟨out, embed_sign_bit run, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (invoke_platform .signBit s).trans kept, ?_, answer.trans matching, ?_⟩⟩
  · have ret := verdict.returns
    rw [projected, view_pc, same, signBitView, view_reg, dispatch.link] at ret
    exact ret
  · have sp := verdict.abi.stack
    rw [projected, view_sp, same, signBitView, view_sp, dispatch.stack, before.stack] at sp
    exact sp
  · have live := verdict.running
    rw [projected, view_live] at live
    exact live
  · exact (preserved .x20 2 rfl).trans (dispatch.input.trans before.input)
  · exact (preserved .x19 1 rfl).trans (dispatch.output.trans before.output)
  · exact (preserved .x21 3 rfl).trans dispatch.infinity
  · intro p stack outRegion
    have outsideScope : ¬narrowed.exclusive p := by
      rintro (inside | inside)
      · exact stack (memStack ▸ inside)
      · exact outRegion (memOut ▸ inside)
    exact (outside p outsideScope).trans
      (congrArg (fun mem : Arm64.Memory => mem.cells p) dispatch.memory)

private theorem y_after_bytes {base : Address} (c : Invocation base) {s t : State}
    (bytes : AfterBytes base c.cpu s t) :
    readWords t.mem (affineY c.cpu).base = readWords s.mem (affineY c.cpu).base := by
  apply Crypto.BlsFp2Mul.read_field_agree
  · have valid : (affineY c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c) (by change 1328+48 ≤ 1488; decide)
    exact valid
  · intro p hit
    have held : (affineY c.cpu).Contains p := hit
    have inside := regionSlice_inside _ _ _ (frame_valid c) (by change 1328+48 ≤ 1488; decide) p held
    have apart := Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 960+320 ≤ 1328) (by change 1328+48 ≤ 1488; decide)
    exact bytes.unchanged p (fun h => apart p ⟨h, held⟩) (fun h => c.stackOutput p ⟨h, inside⟩)

set_option maxRecDepth 23000 in
set_option maxHeartbeats 9000000 in
theorem sign_pair {base : Address} (a b : Invocation base) {s t oldA oldB startA startB : State}
    (affA : AfterAffine base a.cpu startA oldA) (affB : AfterAffine base b.cpu startB oldB)
    (bytesA : AfterBytes base a.cpu oldA s) (bytesB : AfterBytes base b.cpu oldB t)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ 520 ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) s (invokeEvents .signBit s ++ events) outA ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) t (invokeEvents .signBit t ++ events) outB ∧
      AfterSign base a.cpu s outA ∧ AfterSign base b.cpu t outB := by
  let enrichedA := ctxA.enter .signBit bytesA.cursor.pc
  let enrichedB := ctxB.enter .signBit bytesB.cursor.pc
  have valid {start old curr : State} (owner : Invocation base) (affine : AfterAffine base owner.cpu start old)
      (bytes : AfterBytes base owner.cpu old curr) :
      (readWords curr.mem (affineY owner.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [y_after_bytes owner bytes]
    simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFpNeg.ofLE_words] using (affine_encodings affine).2.1
  let left := signBitInvocation a bytesA.cursor enrichedA (valid a affA bytesA)
  let right := signBitInvocation b bytesB.cursor enrichedB (valid b affB bytesB)
  have startedA := entered_effect .signBit base s bytesA.cursor.pc
  have startedB := entered_effect .signBit base t bytesB.cursor.pc
  have sp : s.sp = t.sp := by rw [bytesA.cursor.stack, bytesB.cursor.stack, same.stack]
  have samePublic : Crypto.BlsFpSignBit.ARM64.StandardCall.SamePublic left right := by
    unfold Crypto.BlsFpSignBit.ARM64.StandardCall.SamePublic
    rw [show left.cpu = signBitView base s from sign_cpu _ _ _ _,
      show right.cpu = signBitView base t from sign_cpu _ _ _ _, signBitView, signBitView]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [view_sp, view_sp, startedA.stack, startedB.stack, sp]
    · simp only [Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion, view_reg]
      rw [startedA.first, startedB.first]
      change s.sp + 48#64 = t.sp + 48#64
      rw [sp]
    · simp only [Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion, view_reg]
      rw [startedA.second, startedB.second]
      change s.sp + 96#64 = t.sp + 96#64
      rw [sp]
    · rw [view_reg, view_reg, startedA.link, startedB.link]
  obtain ⟨events, limit, leftPath, rightPath, leftResult, rightResult⟩ :=
    Crypto.BlsFpSignBit.ARM64.StandardCall.compress_pair left right samePublic
  have signA : Crypto.BlsFpSignBit.reference (readWords s.mem (affineY a.cpu).base).bytes =
      BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point a.cpu)).toAffine.2).toNat := by
    rw [y_after_bytes a bytesA]
    exact (affine_encodings affA).2.2.2
  have signB : Crypto.BlsFpSignBit.reference (readWords t.mem (affineY b.cpu).base).bytes =
      BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point b.cpu)).toAffine.2).toNat := by
    rw [y_after_bytes b bytesB]
    exact (affine_encodings affB).2.2.2
  obtain ⟨outA, traceA, outcomeA⟩ := sign_restore a bytesA.cursor enrichedA (valid a affA bytesA) signA leftPath leftResult
  obtain ⟨outB, traceB, outcomeB⟩ := sign_restore b bytesB.cursor enrichedB (valid b affB bytesB) signB rightPath rightResult
  have edgeA := invoke_segment .signBit bytesA.cursor.pc (ctxA.loaded .wrapper) bytesA.cursor.live
  have edgeB := invoke_segment .signBit bytesB.cursor.pc (ctxB.loaded .wrapper) bytesB.cursor.live
  exact ⟨outA, outB, events, limit, edgeA.append traceA, edgeB.append traceB, outcomeA, outcomeB⟩

end Crypto.BlsG1Compress.ARM64
