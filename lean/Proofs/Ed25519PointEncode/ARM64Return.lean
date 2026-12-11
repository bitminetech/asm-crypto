import Proofs.Ed25519PointEncode.ARM64StoreTrace

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay fragment_replay leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs savedRegister frameMem writeWords_word)
open Crypto.X25519.Add.ARM64 (readWords)

def returnedFromStore (s : State) := runDecoded epilogue (encodedPointStored s)

theorem saveAreaBase (s : State) : (saveRegion s).base = s.sp - 96#64 := by
  change s.sp - 448#64 + 352#64 = s.sp - 96#64
  bv_omega

theorem saveAreaValid {base : Word} (c : Invocation base) : (saveRegion c.cpu).Valid :=
  slice_valid c.stackValid (by decide : 352 + 96 ≤ 448) (by decide)

theorem priorSaveCells {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112) :
    SameCellsOn (saveRegion c.cpu).Contains (encodedPointStored s).mem s.mem := by
  intro p prior
  exact storeFrame tail p (fun write => c.stackOutput p
    ⟨slice_inside c.stackValid (by decide : 352 + 96 ≤ 448) (by decide) p prior, write⟩)

theorem returnGrants {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112) :
    let st := encodedPointStored s
    (((st.sp + 96#64) &&& 15#64) == 0#64) = true ∧
      ∀ i : Fin 12, st.mem.canRead (st.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  let st := encodedPointStored s
  have finish := encodeFinish_effect s (storeGrants tail)
  have sp : st.sp + 96#64 = (saveRegion c.cpu).base := by
    rw [show st.sp = s.sp from finish.stack, tail.stack, saveAreaBase]
    bv_omega
  refine ⟨?_, ?_⟩
  · rw [sp, saveAreaBase, BitVec.sub_eq_add_neg]
    exact beq_iff_eq.mpr (addAligned16 _ _ (beq_iff_eq.mp c.stackAligned) (by decide))
  · intro i
    rw [sp]
    have readable := caller_region_read s.mem (saveRegion c.cpu) (saveAreaValid c)
      (fun p hp => tail.stackRead p (slice_inside c.stackValid (by decide : 352 + 96 ≤ 448) (by decide) p hp))
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
    rw [canRead_cells_eq st.mem s.mem _ _ _]
    · exact readable
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact priorSaveCells tail _ (caller_region_contains_offset _ (saveAreaValid c) _
        (by change 8 * i.val + j < 96; have := i.isLt; omega))

theorem returnExact {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112) :
    returnedFromStore s = restoreState (releaseLocals (encodedPointStored s) 96#12) 96#64 :=
  leave_caller (encodedPointStored s) 96#12 (returnGrants tail).1 (returnGrants tail).2

set_option maxRecDepth 12000 in
theorem returnReplay {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112) :
    ∃ seen, Replay (image base) (encodedPointStored s) epilogue seen (returnedFromStore s) ∧
      seen.length = 8 := by
  have finish := encodeFinish_effect s (storeGrants tail)
  have pc : (encodedPointStored s).pc = base + BitVec.ofNat 64 136 := by
    rw [finish.pc, tail.pc, BitVec.add_assoc]
    rfl
  have loaded := codeLoaded_of_cells tail.encoder (m := (encodedPointStored s).mem) (by
    intro i hi
    apply storeFrame tail
    intro out
    exact c.outputShared _ out (.inl (caller_region_contains_offset (encoderRegion base) c.encoderFits i hi)))
  have awake : (returnedFromStore s).status = .Running := by
    rw [returnExact tail]
    exact finish.status.trans tail.live
  obtain ⟨seen, run⟩ := fragment_replay decodes.2.2.2.2.2.2.2.2.2.2.2.2 pc loaded awake
  exact ⟨seen, run, by rw [run.event_count]; rfl⟩

theorem returnRegisters {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112)
    (savedBytes : SameCellsOn (saveRegion c.cpu).Contains s.mem (frameMem c.cpu 96#64))
    (zero : s.readReg64 .x0 = 0#64) :
    let out := returnedFromStore s
    out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧ out.sp = c.cpu.sp ∧
      out.readReg64 .x0 = 0#64 ∧ out.mem = (encodedPointStored s).mem ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
  let st := encodedPointStored s
  let restored := releaseLocals st 96#12
  have localFinish := encodeFinish_effect s (storeGrants tail)
  have savedSP : restored.sp = (saveRegion c.cpu).base := by
    change st.sp + 96#64 = _
    rw [show st.sp = s.sp from localFinish.stack, tail.stack, saveAreaBase]
    bv_omega
  have recalled (i : Fin 12) :
      restored.mem.read64 (restored.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
    rw [savedSP]
    change st.mem.read64 _ = _
    have keep : st.mem.read64 ((saveRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem c.cpu 96#64).read64 ((saveRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have inSave := caller_region_contains_offset (saveRegion c.cpu) (saveAreaValid c)
        (8 * i.val + j.val) (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
      exact (priorSaveCells tail _ inSave).trans (savedBytes _ inSave)
    rw [keep, saveAreaBase, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  rw [returnExact tail]
  have sp : (restoreState restored 96#64).sp = c.cpu.sp := by
    change restored.sp + 96#64 = _
    rw [savedSP, saveAreaBase]
    bv_omega
  refine ⟨?_, localFinish.status.trans tail.live, sp, ?_, rfl, ?_⟩
  · exact recalled ⟨1, by decide⟩
  · change (restoreState restored 96#64).readReg64 .x0 = _
    have untouched : (restoreState restored 96#64).readReg64 .x0 = st.readReg64 .x0 := by
      simp (config := {decide := true}) [restoreState, restoreRegs, releaseLocals, Arm64.Reg.lr,
        Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
        Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
      rfl
    exact untouched.trans (localFinish.resultStatus.trans zero)
  · intro i
    rw [Crypto.HMACSHA256.ARM64.restored_register]
    exact recalled i

end Crypto.Ed25519.PointEncode.ARM64
