import Proofs.BlsG2Compress.ARMBytesGeometry

namespace Crypto.BlsG2Compress.ARM64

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

noncomputable def toBytesView (base : Address) (coefficient : Coefficient) (s : State) : State :=
  let entry := entered coefficient.child s
  view (bytesScope (Callee.toHigh.base base) entry) entry

private theorem bytes_image_loaded {base : Address} (coefficient : Coefficient) (c : Invocation base) {s : State}
    (ctx : Context base c.cpu (entered coefficient.child s)) (i : BytesImage) :
    (imageAt base (.toBytes i)).CodeLoaded (toBytesView base coefficient s).mem := by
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
noncomputable def toBytesInvocation {base : Address} (coefficient : Coefficient) (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s (coefficient.child.offset - 8)) (ctx : Context base c.cpu (entered coefficient.child s))
    (canonical : (readWords s.mem (coefficient.source c.cpu).base).value < Crypto.BlsFpNeg.modulus) :
    BytesInv (Callee.toHigh.base base) := by
  let entry := entered coefficient.child s
  let addr := Callee.toHigh.base base
  let narrowed := bytesScope addr entry
  have dispatch := entered_effect coefficient.child base s cur.pc
  have stack : entry.sp = c.cpu.sp - 304#64 := dispatch.stack.trans cur.stack
  have geometry := bytes_geometry coefficient cur
  have src : bytesIn entry = coefficient.source c.cpu := geometry.source
  have dst : bytesOut entry = coefficient.destination c.cpu := geometry.destination
  have extra : bytesFrame entry = bytesWork c.cpu := geometry.stack
  have cpuSrc : bytesIn (toBytesView base coefficient s) = bytesIn entry := by
    as_aux_lemma =>
      change (⟨(toBytesView base coefficient s).readReg64 .x1, 48⟩ : Region) = _
      rw [show (toBytesView base coefficient s).readReg64 .x1 = entry.readReg64 .x1 from view_reg _ _ _]
      rfl
  have cpuDst : bytesOut (toBytesView base coefficient s) = bytesOut entry := by
    as_aux_lemma =>
      change (⟨(toBytesView base coefficient s).readReg64 .x0, 48⟩ : Region) = _
      rw [show (toBytesView base coefficient s).readReg64 .x0 = entry.readReg64 .x0 from view_reg _ _ _]
      rfl
  have cpuFrame : bytesFrame (toBytesView base coefficient s) = bytesFrame entry := rfl
  have scopeEq : bytesScope addr (toBytesView base coefficient s) = narrowed := by
    as_aux_lemma =>
      change bytesScope addr (toBytesView base coefficient s) = bytesScope addr entry
      unfold Crypto.BlsFpToBytes.ARM64.scope
      rw [cpuSrc, cpuDst, cpuFrame]
  have stackInside (p : Address) (held : (bytesFrame (toBytesView base coefficient s)).Contains p) : (frame c.cpu).Contains p := by
    as_aux_lemma =>
      rw [cpuFrame, extra] at held
      exact regionSlice_inside _ _ _ (frame_valid c) (by change 1232+320 ≤ 1856; decide) p held
  have inputInside (p : Address) (held : (bytesIn (toBytesView base coefficient s)).Contains p) : (frame c.cpu).Contains p := by
    as_aux_lemma =>
      rw [cpuSrc, src] at held
      exact coefficient.source_inside c p held
  have outputInside (p : Address) (held : (bytesOut (toBytesView base coefficient s)).Contains p) :
      (output c.cpu).Contains p :=
    coefficient.destination_inside c p ((cpuDst.trans dst) ▸ held)
  have pool : Crypto.BlsFpToBytes.ARM64.constantsRegion addr = modulusArea base := bytes_pool_eq base
  have constants := affine_constants_stable ctx c.affineConstants
  have noStackCode (i : BytesImage) : (bytesFrame (toBytesView base coefficient s)).Disjoint (Image.area base (.toBytes i)) := by
    as_aux_lemma =>
      intro p ⟨inStack, inCode⟩
      exact c.noCodeWrite p (.inr (stackInside p inStack)) ⟨.toBytes i, inCode⟩
  have noOutCode (i : BytesImage) : (bytesOut (toBytesView base coefficient s)).Disjoint (Image.area base (.toBytes i)) := by
    as_aux_lemma =>
      intro p ⟨inOut, inCode⟩
      exact c.noCodeWrite p (.inl (outputInside p inOut)) ⟨.toBytes i, inCode⟩
  have alignedWork := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 304#64 (eq_of_beq c.alignedSP) (by decide)
  refine {
    cpu := (toBytesView base coefficient s)
    live := dispatch.live.trans cur.live
    pc := (coefficient.target base) ▸ dispatch.pc
    image := bytes_image_loaded coefficient c ctx .wrapper
    canonicalImage := bytes_image_loaded coefficient c ctx .canonical
    multiplyImage := bytes_image_loaded coefficient c ctx .multiply
    returnAligned := ?_
    stackAligned := ?_
    outputAligned := ?_
    inputAligned := ?_
    constantAligned := by rw [pool]; exact constants.modulusAligned
    codeValid := c.validCode (.toBytes .wrapper)
    canonicalValid := c.validCode (.toBytes .canonical)
    multiplyValid := c.validCode (.toBytes .multiply)
    constantsValid := pool.symm ▸ constants.modulusValid
    stackValid := (cpuFrame.trans extra).symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1232+320 ≤ 1856; decide)
    inputValid := (cpuSrc.trans src).symm ▸ coefficient.source_valid c
    outputValid := (cpuDst.trans dst).symm ▸ coefficient.destination_valid c
    stackCode := noStackCode .wrapper
    stackCanonical := noStackCode .canonical
    stackMultiply := noStackCode .multiply
    stackConstants := fun p both => c.noConstantWrite p (.inr (stackInside p both.1)) (.inr (.inl both.2))
    stackInput := ?_
    stackOutput := fun p both => c.stackOutput p ⟨outputInside p both.2, stackInside p both.1⟩
    outputCode := noOutCode .wrapper
    outputCanonical := noOutCode .canonical
    outputMultiply := noOutCode .multiply
    outputConstants := fun p both => c.noConstantWrite p (.inl (outputInside p both.1)) (.inr (.inl both.2))
    readInput := ?_
    readConstants := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inl held)))))
      (ctx.read p (c.readConstants p (.inr (.inl held))))
    readStack := fun p held => field_read_view (.inr (.inl (cpuFrame ▸ held))) (ctx.read p (c.readFrame p (stackInside p held)))
    writeStack := fun p held => field_write_view (.inl (cpuFrame ▸ held)) (ctx.write p (c.writeFrame p (stackInside p held)))
    writeOutput := fun p held => field_write_view (.inr (cpuDst ▸ held)) (ctx.write p (c.writeOutput p (outputInside p held)))
    outputInput := fun p both => c.stackOutput p ⟨outputInside p both.1, inputInside p both.2⟩
    inputCanonical := ?_
    constantsMatch := ?_
    inverseMatch := ?_
    permissions := scopeEq.symm ▸ view_scoped _ _ }
  · as_aux_lemma =>
      change ((toBytesView base coefficient s).readReg64 .lr).toNat % 4 = 0
      rw [toBytesView, view_reg, dispatch.link]
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
      cases coefficient <;> decide
  · as_aux_lemma =>
      change (toBytesView base coefficient s).spAligned = true
      rw [State.spAligned, toBytesView, view_sp, stack, alignedWork]
      decide
  · as_aux_lemma =>
      rw [cpuDst, dst]
      have aligned (off : BitVec 64) (h : off.toNat % 8 = 0) :
          ((output c.cpu).base + off).toNat % 8 = 0 := by
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, c.alignedOutput, h] <;> decide
      cases coefficient
      · exact aligned 0#64 (by decide)
      · exact aligned 48#64 (by decide)
  · as_aux_lemma =>
      rw [cpuSrc, src]
      have h := congrArg BitVec.toNat alignedWork
      change (c.cpu.sp - 304#64).toNat &&& (2^4-1) = 0 at h
      rw [Nat.and_two_pow_sub_one_eq_mod] at h
      cases coefficient
      · change (affineHigh c.cpu).base.toNat % 8 = 0
        rw [affine_high_eq]
        change (c.cpu.sp - 304#64 + 48#64).toNat % 8 = 0
        rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
        change ((c.cpu.sp - 304#64).toNat + 48) % 8 = 0
        omega
      · change (affineLow c.cpu).base.toNat % 8 = 0
        rw [affine_low_eq]
        change (c.cpu.sp - 304#64).toNat % 8 = 0
        omega
  · as_aux_lemma =>
      rw [cpuFrame, extra, cpuSrc, src]
      exact coefficient.work_source c
  · as_aux_lemma =>
      intro p held
      have away : ¬(bytesOut entry).Contains p :=
        fun both => c.stackOutput p ⟨coefficient.destination_inside c p (dst ▸ both), inputInside p held⟩
      have accessible : narrowed.protected p := .inl (.inr (.inr (.inr (.inr ⟨cpuSrc ▸ held, away⟩))))
      exact field_read_view accessible (ctx.read p (c.readFrame p (inputInside p held)))
  · as_aux_lemma =>
      change (readWords (toBytesView base coefficient s).mem (bytesIn (toBytesView base coefficient s)).base).value < _
      rw [cpuSrc, src, toBytesView, view_mem, field_words_view, dispatch.memory]
      exact canonical
  · as_aux_lemma =>
      change readWords (toBytesView base coefficient s).mem (Crypto.BlsFpToBytes.ARM64.constantsRegion addr).base = _
      rw [toBytesView, view_mem, field_words_view, pool]
      exact constants.modulusValue
  · as_aux_lemma =>
      change (toBytesView base coefficient s).mem.read64 ((Crypto.BlsFpToBytes.ARM64.constantsRegion addr).base + 48#64) = _
      rw [toBytesView, view_mem, restricted_read64, pool]
      exact constants.inverseValue

theorem bytes_cpu {base : Address} (coefficient : Coefficient) (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s (coefficient.child.offset - 8)) (ctx : Context base c.cpu (entered coefficient.child s)) (canonical) :
    (toBytesInvocation coefficient c cur ctx canonical).cpu = toBytesView base coefficient s := rfl

def Coefficient.encoding (i : Coefficient) (origin : State) : List UInt8 :=
  let x := (Crypto.BlsG2Affine.decode (point origin)).toAffine.1
  (fieldBytes (match i with
    | .high => x.c1
    | .low => x.c0)).toList

structure AfterBytes (coefficient : Coefficient) (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out (coefficient.child.offset + 4)
  platform : Platform before out
  infinity : out.readReg64 .x21 = before.readReg64 .x21
  encoding : (readWords out.mem (coefficient.destination origin).base).bytes.toList =
    coefficient.encoding origin
  unchanged : ∀ p, ¬(bytesWork origin).Contains p → ¬(coefficient.destination origin).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
private theorem bytes_restore {base : Address} (coefficient : Coefficient) (c : Invocation base) {s t : State} {events}
    (before : Cursor base c.cpu s (coefficient.child.offset - 8)) (ctx : Context base c.cpu (entered coefficient.child s))
    (canonical : (readWords s.mem (coefficient.source c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (matching : Crypto.BlsFpToBytes.reference (readWords s.mem (coefficient.source c.cpu).base).bytes =
      coefficient.encoding c.cpu)
    (walk : Crypto.ARM64.Linked.LinkedExecution (Crypto.BlsFpToBytes.ARM64.imageAt (Callee.toHigh.base base))
      (toBytesInvocation coefficient c before ctx canonical).cpu events t)
    (verdict : Crypto.BlsFpToBytes.ARM64.Result (toBytesInvocation coefficient c before ctx canonical) t) :
    ∃ out, Crypto.ARM64.Linked.LinkedExecution (imageAt base) (entered coefficient.child s) events out ∧
      AfterBytes coefficient base c.cpu s out := by
  let entry := entered coefficient.child s
  let narrowed := bytesScope (Callee.toHigh.base base) entry
  let invoked := toBytesInvocation coefficient c before ctx canonical
  have dispatch := entered_effect coefficient.child base s before.pc
  have same := bytes_cpu coefficient c before ctx canonical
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
  have geometry := bytes_geometry coefficient before
  have smallDst : (bytesOut invoked.cpu).base = (coefficient.destination c.cpu).base := by
    change invoked.cpu.readReg64 .x0 = _
    rw [same, toBytesView, view_reg]
    exact congrArg Region.base geometry.destination
  have smallSrc : (bytesIn invoked.cpu).base = (coefficient.source c.cpu).base := by
    change invoked.cpu.readReg64 .x1 = _
    rw [same, toBytesView, view_reg]
    exact congrArg Region.base geometry.source
  have answer := verdict.bytes
  change (readWords t.mem (bytesOut invoked.cpu).base).bytes.toList =
    Crypto.BlsFpToBytes.reference (readWords invoked.cpu.mem (bytesIn invoked.cpu).base).bytes at answer
  rw [smallDst, smallSrc, projected, view_mem, field_words_view, same, toBytesView, view_mem,
    field_words_view, dispatch.memory] at answer
  have kept : Platform entry out := by
    have h := platform_of_abi verdict.abi
    rw [projected, same] at h
    exact platform_of_view narrowed h
  refine ⟨out, embed_to_bytes run, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (invoke_platform coefficient.child s).trans kept, ?_, answer.trans matching, ?_⟩⟩
  · have ret := verdict.returns
    rw [projected, view_pc, same, toBytesView, view_reg, dispatch.link] at ret
    exact ret
  · have sp := verdict.abi.stack
    rw [projected, view_sp, same, toBytesView, view_sp, dispatch.stack, before.stack] at sp
    exact sp
  · have live := verdict.running
    rw [projected, view_live] at live
    exact live
  · exact (preserved .x19 1 rfl).trans (dispatch.input.trans before.input)
  · exact (preserved .x20 2 rfl).trans (dispatch.output.trans before.output)
  · exact (preserved .x21 3 rfl).trans dispatch.infinity
  · intro p stack outRegion
    have outsideScope : ¬narrowed.exclusive p := by
      rintro (inside | inside)
      · exact stack (geometry.stack ▸ inside)
      · exact outRegion (geometry.destination ▸ inside)
    exact (outside p outsideScope).trans
      (congrArg (fun mem : Arm64.Memory => mem.cells p) dispatch.memory)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 9000000 in
theorem bytes_pair {base : Address} (coefficient : Coefficient) (a b : Invocation base) {s t : State}
    (curA : Cursor base a.cpu s (coefficient.child.offset - 8))
    (curB : Cursor base b.cpu t (coefficient.child.offset - 8))
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (same : SamePublic a.cpu b.cpu)
    (validA : (readWords s.mem (coefficient.source a.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (validB : (readWords t.mem (coefficient.source b.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (matchedA : Crypto.BlsFpToBytes.reference (readWords s.mem (coefficient.source a.cpu).base).bytes =
      coefficient.encoding a.cpu)
    (matchedB : Crypto.BlsFpToBytes.reference (readWords t.mem (coefficient.source b.cpu).base).bytes =
      coefficient.encoding b.cpu) :
    ∃ outA outB events, events.length ≤ 504 ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) s (invokeEvents coefficient.child s ++ events) outA ∧
      Crypto.ARM64.Linked.LinkedExecution (imageAt base) t (invokeEvents coefficient.child t ++ events) outB ∧
      AfterBytes coefficient base a.cpu s outA ∧ AfterBytes coefficient base b.cpu t outB := by
  let enrichedA := ctxA.enter coefficient.child curA.pc
  let enrichedB := ctxB.enter coefficient.child curB.pc
  let left := toBytesInvocation coefficient a curA enrichedA validA
  let right := toBytesInvocation coefficient b curB enrichedB validB
  have startedA := entered_effect coefficient.child base s curA.pc
  have startedB := entered_effect coefficient.child base t curB.pc
  have sp : s.sp = t.sp := by rw [curA.stack, curB.stack, same.stack]
  have outputRegister : s.readReg64 .x20 = t.readReg64 .x20 :=
    curA.output.trans (same.output.trans curB.output.symm)
  have publicInputs : Crypto.BlsFpToBytes.ARM64.SamePublic left right := by
    unfold Crypto.BlsFpToBytes.ARM64.SamePublic
    rw [show left.cpu = toBytesView base coefficient s from bytes_cpu _ _ _ _ _,
      show right.cpu = toBytesView base coefficient t from bytes_cpu _ _ _ _ _, toBytesView, toBytesView]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [view_sp, view_sp, startedA.stack, startedB.stack, sp]
    · simp only [Crypto.BlsFpToBytes.ARM64.inputRegion, view_reg]
      rw [startedA.second, startedB.second]
      cases coefficient <;> simp [Coefficient.child, Callee.second, sp]
    · simp only [Crypto.BlsFpToBytes.ARM64.outputRegion, view_reg]
      rw [startedA.first, startedB.first]
      cases coefficient <;> simp [Coefficient.child, Callee.first, outputRegister]
    · rw [view_reg, view_reg, startedA.link, startedB.link]
  obtain ⟨events, limit, leftPath, rightPath, leftResult, rightResult⟩ :=
    Crypto.BlsFpToBytes.ARM64.compress_pair left right publicInputs
  obtain ⟨outA, traceA, outcomeA⟩ := bytes_restore coefficient a curA enrichedA validA matchedA leftPath leftResult
  obtain ⟨outB, traceB, outcomeB⟩ := bytes_restore coefficient b curB enrichedB validB matchedB rightPath rightResult
  have edgeA := invoke_segment coefficient.child curA.pc (ctxA.loaded .wrapper) curA.live
  have edgeB := invoke_segment coefficient.child curB.pc (ctxB.loaded .wrapper) curB.live
  exact ⟨outA, outB, events, limit, edgeA.append traceA, edgeB.append traceB, outcomeA, outcomeB⟩

end Crypto.BlsG2Compress.ARM64
