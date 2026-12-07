import Proofs.BlsG1Compress.ARMFieldCalls
import Proofs.BlsG1Compress.ARMFieldMemory

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_sp view_pc view_live view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

local notation "BytesInv" => Crypto.BlsFpToBytes.ARM64.Invocation
local notation "bytesScope" => Crypto.BlsFpToBytes.ARM64.scope
local notation "bytesIn" => Crypto.BlsFpToBytes.ARM64.inputRegion
local notation "bytesOut" => Crypto.BlsFpToBytes.ARM64.outputRegion
local notation "bytesFrame" => Crypto.BlsFpToBytes.ARM64.stackRegion

noncomputable def toBytesView (base : Address) (s : State) : State :=
  let entry := entered .toBytes s
  view (bytesScope (Callee.toBytes.base base) entry) entry

private theorem bytes_image_loaded {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu (entered .toBytes s)) (i : BytesImage) :
    (imageAt base (.toBytes i)).CodeLoaded (toBytesView base s).mem := by
  apply field_code_view (ctx.loaded (.toBytes i))
  intro k fits
  rw [field_image_base]
  have inside := caller_region_contains_offset _ (c.validCode (.toBytes i)) k (field_image_size base i ▸ fits)
  cases i
  · exact .inl (.inl inside)
  · exact .inl (.inr (.inl inside))
  · exact .inl (.inr (.inr (.inl inside)))

set_option maxRecDepth 85000 in
set_option maxHeartbeats 9000000 in
noncomputable def toBytesInvocation {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 104) (ctx : Context base c.cpu (entered .toBytes s))
    (canonical : (readWords s.mem (affineX c.cpu).base).value < Crypto.BlsFpNeg.modulus) :
    BytesInv (Callee.toBytes.base base) := by
  let entry := entered .toBytes s
  let addr := Callee.toBytes.base base
  let narrowed := bytesScope addr entry
  have dispatch := entered_effect .toBytes base s cur.pc
  have stack : entry.sp = c.cpu.sp - 208#64 := dispatch.stack.trans cur.stack
  have src : bytesIn entry = affineX c.cpu := by
    as_aux_lemma =>
      change (⟨entry.readReg64 .x1, 48⟩ : Region) = _
      rw [dispatch.second]
      change (⟨s.sp, 48⟩ : Region) = _
      rw [cur.stack, affine_x_eq]
  have dst : bytesOut entry = output c.cpu := by
    as_aux_lemma =>
      change (⟨entry.readReg64 .x0, 48⟩ : Region) = _
      rw [dispatch.first]
      change (⟨s.readReg64 .x19, 48⟩ : Region) = _
      rw [cur.output]
      rfl
  have extra : bytesFrame entry = regionSlice (frame c.cpu) 960 320 := by
    as_aux_lemma =>
      change (⟨entry.sp - 320#64, 320⟩ : Region) = _
      rw [stack, BitVec.sub_sub, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
      rfl
  have cpuSrc : bytesIn (toBytesView base s) = bytesIn entry := by
    as_aux_lemma =>
      change (⟨(toBytesView base s).readReg64 .x1, 48⟩ : Region) = _
      rw [show (toBytesView base s).readReg64 .x1 = entry.readReg64 .x1 from view_reg _ _ _]
      rfl
  have cpuDst : bytesOut (toBytesView base s) = bytesOut entry := by
    as_aux_lemma =>
      change (⟨(toBytesView base s).readReg64 .x0, 48⟩ : Region) = _
      rw [show (toBytesView base s).readReg64 .x0 = entry.readReg64 .x0 from view_reg _ _ _]
      rfl
  have cpuFrame : bytesFrame (toBytesView base s) = bytesFrame entry := rfl
  have scopeEq : bytesScope addr (toBytesView base s) = narrowed := by
    as_aux_lemma =>
      change bytesScope addr (toBytesView base s) = bytesScope addr entry
      unfold Crypto.BlsFpToBytes.ARM64.scope
      rw [cpuSrc, cpuDst, cpuFrame]
  have stackInside (p : Address) (held : (bytesFrame (toBytesView base s)).Contains p) : (frame c.cpu).Contains p := by
    as_aux_lemma =>
      rw [cpuFrame, extra] at held
      exact regionSlice_inside _ _ _ (frame_valid c) (by change 960+320 ≤ 1488; decide) p held
  have inputInside (p : Address) (held : (bytesIn (toBytesView base s)).Contains p) : (frame c.cpu).Contains p := by
    as_aux_lemma =>
      rw [cpuSrc, src] at held
      exact regionSlice_inside _ _ _ (frame_valid c) (by change 1280+48 ≤ 1488; decide) p held
  have pool : Crypto.BlsFpToBytes.ARM64.constantsRegion addr = modulusArea base := bytes_pool_eq base
  have constants := affine_constants_stable ctx c.affineConstants
  have noStackCode (i : BytesImage) : (bytesFrame (toBytesView base s)).Disjoint (Image.area base (.toBytes i)) := by
    as_aux_lemma =>
      intro p ⟨inStack, inCode⟩
      exact c.noCodeWrite p (.inr (stackInside p inStack)) ⟨.toBytes i, inCode⟩
  have noOutCode (i : BytesImage) : (bytesOut (toBytesView base s)).Disjoint (Image.area base (.toBytes i)) := by
    as_aux_lemma =>
      intro p ⟨inOut, inCode⟩
      exact c.noCodeWrite p (.inl ((cpuDst.trans dst) ▸ inOut)) ⟨.toBytes i, inCode⟩
  have alignedWork := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 208#64 (eq_of_beq c.alignedSP) (by decide)
  refine {
    cpu := (toBytesView base s)
    live := dispatch.live.trans cur.live
    pc := dispatch.pc
    image := bytes_image_loaded c ctx .wrapper
    canonicalImage := bytes_image_loaded c ctx .canonical
    multiplyImage := bytes_image_loaded c ctx .multiply
    returnAligned := ?_
    stackAligned := ?_
    outputAligned := by change (bytesOut (toBytesView base s)).base.toNat % 8 = 0; rw [cpuDst, dst]; exact c.alignedOutput
    inputAligned := ?_
    constantAligned := by rw [pool]; exact constants.modulusAligned
    codeValid := c.validCode (.toBytes .wrapper)
    canonicalValid := c.validCode (.toBytes .canonical)
    multiplyValid := c.validCode (.toBytes .multiply)
    constantsValid := pool.symm ▸ constants.modulusValid
    stackValid := (cpuFrame.trans extra).symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 960+320 ≤ 1488; decide)
    inputValid := (cpuSrc.trans src).symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1280+48 ≤ 1488; decide)
    outputValid := (cpuDst.trans dst).symm ▸ c.validOutput
    stackCode := noStackCode .wrapper
    stackCanonical := noStackCode .canonical
    stackMultiply := noStackCode .multiply
    stackConstants := fun p both => c.noConstantWrite p (.inr (stackInside p both.1)) (.inr (.inl both.2))
    stackInput := ?_
    stackOutput := fun p both => c.stackOutput p ⟨(cpuDst.trans dst) ▸ both.2, stackInside p both.1⟩
    outputCode := noOutCode .wrapper
    outputCanonical := noOutCode .canonical
    outputMultiply := noOutCode .multiply
    outputConstants := fun p both => c.noConstantWrite p (.inl ((cpuDst.trans dst) ▸ both.1)) (.inr (.inl both.2))
    readInput := ?_
    readConstants := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inl held)))))
      (ctx.read p (c.readConstants p (.inr (.inl held))))
    readStack := fun p held => field_read_view (.inr (.inl (cpuFrame ▸ held))) (ctx.read p (c.readFrame p (stackInside p held)))
    writeStack := fun p held => field_write_view (.inl (cpuFrame ▸ held)) (ctx.write p (c.writeFrame p (stackInside p held)))
    writeOutput := fun p held => field_write_view (.inr (cpuDst ▸ held)) (ctx.write p (c.writeOutput p ((cpuDst.trans dst) ▸ held)))
    outputInput := fun p both => c.stackOutput p ⟨(cpuDst.trans dst) ▸ both.1, inputInside p both.2⟩
    inputCanonical := ?_
    constantsMatch := ?_
    inverseMatch := ?_
    permissions := scopeEq.symm ▸ view_scoped _ _ }
  · as_aux_lemma =>
      change ((toBytesView base s).readReg64 .lr).toNat % 4 = 0
      rw [toBytesView, view_reg, dispatch.link]
      change (base + 116#64).toNat % 4 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
      decide
  · as_aux_lemma =>
      change (toBytesView base s).spAligned = true
      rw [State.spAligned, toBytesView, view_sp, stack, alignedWork]
      decide
  · as_aux_lemma =>
      change (bytesIn (toBytesView base s)).base.toNat % 8 = 0
      rw [cpuSrc, src, affine_x_eq]
      have h := congrArg BitVec.toNat alignedWork
      change (c.cpu.sp - 208#64).toNat &&& (2^4-1) = 0 at h
      rw [Nat.and_two_pow_sub_one_eq_mod] at h
      change (c.cpu.sp - 208#64).toNat % 8 = 0
      omega
  · as_aux_lemma =>
      rw [cpuFrame, extra, cpuSrc, src]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide : 960+320 ≤ 1280) (by change 1280+48 ≤ 1488; decide)
  · as_aux_lemma =>
      intro p held
      have away : ¬(bytesOut entry).Contains p :=
        fun both => c.stackOutput p ⟨dst ▸ both, inputInside p held⟩
      have accessible : narrowed.protected p := .inl (.inr (.inr (.inr (.inr ⟨cpuSrc ▸ held, away⟩))))
      exact field_read_view accessible (ctx.read p (c.readFrame p (inputInside p held)))
  · as_aux_lemma =>
      change (readWords (toBytesView base s).mem (bytesIn (toBytesView base s)).base).value < _
      rw [cpuSrc, src, toBytesView, view_mem, field_words_view, dispatch.memory]
      exact canonical
  · as_aux_lemma =>
      change readWords (toBytesView base s).mem (Crypto.BlsFpToBytes.ARM64.constantsRegion addr).base = _
      rw [toBytesView, view_mem, field_words_view, pool]
      exact constants.modulusValue
  · as_aux_lemma =>
      change (toBytesView base s).mem.read64 ((Crypto.BlsFpToBytes.ARM64.constantsRegion addr).base + 48#64) = _
      rw [toBytesView, view_mem, restricted_read64, pool]
      exact constants.inverseValue

private theorem bytes_cpu {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 104) (ctx : Context base c.cpu (entered .toBytes s)) (canonical) :
    (toBytesInvocation c cur ctx canonical).cpu = toBytesView base s := rfl

theorem affine_encodings {base : Address} {origin before s : State} (state : AfterAffine base origin before s) :
    let x := (readWords s.mem (affineX origin).base).bytes
    let y := (readWords s.mem (affineY origin).base).bytes
    Crypto.BlsFpNeg.Valid x ∧ Crypto.BlsFpNeg.Valid y ∧
      Crypto.BlsFpToBytes.reference x = (fieldBytes (Crypto.BlsG1Affine.decode (point origin)).toAffine.1).toList ∧
      Crypto.BlsFpSignBit.reference y = BitVec.ofNat 64
        (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point origin)).toAffine.2).toNat := by
  apply affine_words
  simpa only [Crypto.BlsFpNeg.ofLE_words] using state.pointValue

structure AfterBytes (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 116
  platform : Platform before out
  infinity : out.readReg64 .x21 = before.readReg64 .x21
  encoding : (readWords out.mem (output origin).base).bytes.toList =
    (fieldBytes (Crypto.BlsG1Affine.decode (point origin)).toAffine.1).toList
  unchanged : ∀ p, ¬(regionSlice (frame origin) 960 320).Contains p → ¬(output origin).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
private theorem bytes_restore {base : Address} (c : Invocation base) {s t : State} {events}
    (before : Cursor base c.cpu s 104) (ctx : Context base c.cpu (entered .toBytes s))
    (canonical : (readWords s.mem (affineX c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (matching : Crypto.BlsFpToBytes.reference (readWords s.mem (affineX c.cpu).base).bytes =
      (fieldBytes (Crypto.BlsG1Affine.decode (point c.cpu)).toAffine.1).toList)
    (walk : Crypto.ARM64.Linked.LinkedExecution (Crypto.BlsFpToBytes.ARM64.imageAt (Callee.toBytes.base base))
      (toBytesInvocation c before ctx canonical).cpu events t)
    (verdict : Crypto.BlsFpToBytes.ARM64.Result (toBytesInvocation c before ctx canonical) t) :
    ∃ out, Crypto.ARM64.Linked.LinkedExecution (imageAt base) (entered .toBytes s) events out ∧
      AfterBytes base c.cpu s out := by
  let entry := entered .toBytes s
  let narrowed := bytesScope (Callee.toBytes.base base) entry
  let invoked := toBytesInvocation c before ctx canonical
  have dispatch := entered_effect .toBytes base s before.pc
  have same := bytes_cpu c before ctx canonical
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
  have dst : (bytesOut entry).base = (output c.cpu).base := dispatch.first.trans before.output
  have src : (bytesIn entry).base = (affineX c.cpu).base := by
    change entry.readReg64 .x1 = _
    rw [dispatch.second]
    change s.sp = _
    rw [before.stack, affine_x_eq]
  have smallDst : (bytesOut invoked.cpu).base = (output c.cpu).base := by
    change invoked.cpu.readReg64 .x0 = _
    rw [same, toBytesView, view_reg]
    exact dst
  have smallSrc : (bytesIn invoked.cpu).base = (affineX c.cpu).base := by
    change invoked.cpu.readReg64 .x1 = _
    rw [same, toBytesView, view_reg]
    exact src
  have memStack : bytesFrame entry = regionSlice (frame c.cpu) 960 320 := by
    change (⟨entry.sp - 320#64, 320⟩ : Region) = _
    rw [dispatch.stack, before.stack, BitVec.sub_sub, frame,
      Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have memOut : bytesOut entry = output c.cpu := by
    change (⟨(bytesOut entry).base, 48⟩ : Region) = ⟨(output c.cpu).base, 48⟩
    rw [dst]
  have answer := verdict.bytes
  change (readWords t.mem (bytesOut invoked.cpu).base).bytes.toList =
    Crypto.BlsFpToBytes.reference (readWords invoked.cpu.mem (bytesIn invoked.cpu).base).bytes at answer
  rw [smallDst, smallSrc, projected, view_mem, field_words_view, same, toBytesView, view_mem,
    field_words_view, dispatch.memory] at answer
  have kept : Platform entry out := by
    have h := platform_of_abi verdict.abi
    rw [projected, same] at h
    exact platform_of_view narrowed h
  refine ⟨out, embed_to_bytes run, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (invoke_platform .toBytes s).trans kept, ?_, answer.trans matching, ?_⟩⟩
  · have ret := verdict.returns
    rw [projected, view_pc, same, toBytesView, view_reg, dispatch.link] at ret
    exact ret
  · have sp := verdict.abi.stack
    rw [projected, view_sp, same, toBytesView, view_sp, dispatch.stack, before.stack] at sp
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

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem bytes_pair {base : Address} (a b : Invocation base) {s t : State} {startA startB : State}
    (affineA : AfterAffine base a.cpu startA s) (affineB : AfterAffine base b.cpu startB t)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ 504 ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) s (invokeEvents .toBytes s ++ events) outA ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) t (invokeEvents .toBytes t ++ events) outB ∧
      AfterBytes base a.cpu s outA ∧ AfterBytes base b.cpu t outB := by
  let enrichedA := ctxA.enter .toBytes affineA.cursor.pc
  let enrichedB := ctxB.enter .toBytes affineB.cursor.pc
  have valid {curr before : State} (owner : Invocation base) (old : AfterAffine base owner.cpu before curr) :
      (readWords curr.mem (affineX owner.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFpNeg.ofLE_words] using (affine_encodings old).1
  let left := toBytesInvocation a affineA.cursor enrichedA (valid a affineA)
  let right := toBytesInvocation b affineB.cursor enrichedB (valid b affineB)
  have startedA := entered_effect .toBytes base s affineA.cursor.pc
  have startedB := entered_effect .toBytes base t affineB.cursor.pc
  have sp : s.sp = t.sp := by rw [affineA.cursor.stack, affineB.cursor.stack, same.stack]
  have outRegister : s.readReg64 .x19 = t.readReg64 .x19 :=
    affineA.cursor.output.trans (same.output.trans affineB.cursor.output.symm)
  have samePublic : Crypto.BlsFpToBytes.ARM64.SamePublic left right := by
    unfold Crypto.BlsFpToBytes.ARM64.SamePublic
    rw [show left.cpu = toBytesView base s from bytes_cpu _ _ _ _,
      show right.cpu = toBytesView base t from bytes_cpu _ _ _ _, toBytesView, toBytesView]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [view_sp, view_sp, startedA.stack, startedB.stack, sp]
    · simp only [Crypto.BlsFpToBytes.ARM64.inputRegion, view_reg]
      rw [startedA.second, startedB.second]
      exact sp
    · simp only [Crypto.BlsFpToBytes.ARM64.outputRegion, view_reg]
      rw [startedA.first, startedB.first]
      exact outRegister
    · rw [view_reg, view_reg, startedA.link, startedB.link]
  obtain ⟨events, limit, leftPath, rightPath, leftResult, rightResult⟩ :=
    Crypto.BlsFpToBytes.ARM64.compress_pair left right samePublic
  obtain ⟨outA, traceA, outcomeA⟩ := bytes_restore a affineA.cursor enrichedA (valid a affineA)
    (affine_encodings affineA).2.2.1 leftPath leftResult
  obtain ⟨outB, traceB, outcomeB⟩ := bytes_restore b affineB.cursor enrichedB (valid b affineB)
    (affine_encodings affineB).2.2.1 rightPath rightResult
  have edgeA := invoke_segment .toBytes affineA.cursor.pc (ctxA.loaded .wrapper) affineA.cursor.live
  have edgeB := invoke_segment .toBytes affineB.cursor.pc (ctxB.loaded .wrapper) affineB.cursor.live
  exact ⟨outA, outB, events, limit, edgeA.append traceA, edgeB.append traceB, outcomeA, outcomeB⟩

end Crypto.BlsG1Compress.ARM64
