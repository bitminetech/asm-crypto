import Proofs.Ed25519PointEncode.ARM64FieldPaired

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (call_observation_public)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word)
open Crypto.Poly1305.ARM64 (releaseLocals)

private theorem branchStack (s : State) (delta : Word) :
    (Crypto.Ed25519.PublicKey.ARM64.linkedBranch s delta).sp = s.sp := rfl

theorem callerPrefixPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    (tick : Nat) :
    ∃ seen, NativePath base (stationary (borrow base c.cpu)) tick c.cpu seen (powerEntry c.cpu) ∧
      NativePath base (stationary (borrow base d.cpu)) tick d.cpu seen (powerEntry d.cpu) ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨xs, runC, _, traceC, ownC⟩ := callerPrefix c tick
  obtain ⟨ys, runD, _, traceD, ownD⟩ := callerPrefix d tick
  obtain ⟨_, _, _, _, _, _, pcC⟩ := wrapperPowerParts c
  obtain ⟨_, _, _, _, _, _, pcD⟩ := wrapperPowerParts d
  have preSP (q : Invocation base) : (powerPrepared q.cpu).sp = q.cpu.sp - 192#64 := by
    calc
      (powerPrepared q.cpu).sp =
        (Crypto.Ed25519.PublicKey.ARM64.linkedBranch (powerPrepared q.cpu) powerDisplacement).sp :=
          (branchStack _ _).symm
      _ = q.cpu.sp - 192#64 := (powerEntry_arguments q).stack
  have sp : (powerPrepared c.cpu).sp = (powerPrepared d.cpu).sp := by
    rw [preSP c, preSP d, sameInputs.stack]
  have branch := call_observation_public (s := powerPrepared c.cpu) (t := powerPrepared d.cpu)
    powerDisplacement (pcC.trans pcD.symm) sp
  have same : xs = ys := by
    rw [traceC, traceD, prologueEventsPublic sameInputs, powerArgsEventsPublic sameInputs, branch]
  rw [← same] at runD ownD
  exact ⟨xs, runC, runD, ownC, ownD⟩

theorem storePaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    {s t : State} (left : EncoderTail c s 112) (right : EncoderTail d t 112) (tick : Nat) :
    ∃ seen, NativePath base (stationary (borrow base c.cpu)) tick s seen (encodedPointStored s) ∧
      NativePath base (stationary (borrow base d.cpu)) tick t seen (encodedPointStored t) ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨xs, runC, _, traceC, ownC⟩ := storeRoutine left tick
  obtain ⟨ys, runD, _, traceD, ownD⟩ := storeRoutine right tick
  have pc := left.pc.trans right.pc.symm
  have sp := left.stack.trans ((congrArg (· - 192#64) sameInputs.stack).trans right.stack.symm)
  have dst := left.destination.trans (sameInputs.destination.trans right.destination.symm)
  have same : xs = ys := by
    rw [traceC, traceD, storeTraceShape s (storeGrants left), storeTraceShape t (storeGrants right), pc, sp]
    unfold storeAccesses
    rw [sp, dst]
  rw [← same] at runD ownD
  exact ⟨xs, runC, runD, ownC, ownD⟩

private theorem savedReturnWord {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112)
    (savedBytes : SameCellsOn (saveRegion c.cpu).Contains s.mem (frameMem c.cpu 96#64)) :
    let st := releaseLocals (encodedPointStored s) 96#12
    st.mem.read64 (st.sp + 8#64) = c.cpu.readReg64 .lr := by
  let st := encodedPointStored s
  have sp : st.sp + 96#64 = (saveRegion c.cpu).base := by
    rw [show st.sp = s.sp from (encodeFinish_effect s (storeGrants tail)).stack, tail.stack, saveAreaBase]
    bv_omega
  change st.mem.read64 (st.sp + 96#64 + 8#64) = _
  rw [sp]
  have keep : st.mem.read64 ((saveRegion c.cpu).base + 8#64) =
      (frameMem c.cpu 96#64).read64 ((saveRegion c.cpu).base + 8#64) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    have inSave := caller_region_contains_offset (saveRegion c.cpu) (saveAreaValid c) (8 + j.val)
      (by change 8 + j.val < 96; have := j.isLt; omega)
    exact (priorSaveCells tail _ inSave).trans (savedBytes _ inSave)
  rw [keep, saveAreaBase, frameMem]
  exact writeWords_word _ _ _ 12 1 (by decide) (by decide)

theorem returnPaired {base : Word} {c d : Invocation base} (sameInputs : SamePublic c d)
    {s t : State} (left : EncoderTail c s 112) (right : EncoderTail d t 112)
    (savedC : SameCellsOn (saveRegion c.cpu).Contains s.mem (frameMem c.cpu 96#64))
    (savedD : SameCellsOn (saveRegion d.cpu).Contains t.mem (frameMem d.cpu 96#64)) (tick : Nat) :
    ∃ seen, NativePath base (stationary (borrow base c.cpu)) tick (encodedPointStored s) seen (returnedFromStore s) ∧
      NativePath base (stationary (borrow base d.cpu)) tick (encodedPointStored t) seen (returnedFromStore t) ∧
      (∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ seen, CallAccess (borrow base d.cpu) (observedAccessEvent e)) := by
  obtain ⟨xs, runC, _, traceC, ownC⟩ := returnRoutine left tick
  obtain ⟨ys, runD, _, traceD, ownD⟩ := returnRoutine right tick
  have pc : (encodedPointStored s).pc = (encodedPointStored t).pc := by
    rw [(encodeFinish_effect s (storeGrants left)).pc, (encodeFinish_effect t (storeGrants right)).pc,
      left.pc, right.pc]
  have sp : (encodedPointStored s).sp = (encodedPointStored t).sp := by
    rw [(encodeFinish_effect s (storeGrants left)).stack, (encodeFinish_effect t (storeGrants right)).stack,
      left.stack, right.stack, sameInputs.stack]
  have first : instructionObservation (Crypto.Poly1305.ARM64.addImm .sp .sp 96#12) (encodedPointStored s) =
      instructionObservation (Crypto.Poly1305.ARM64.addImm .sp .sp 96#12) (encodedPointStored t) :=
    sp_immediate_observation_eq .ADD 96#12 false _ _ pc sp
  have lastPC : (releaseLocals (encodedPointStored s) 96#12).pc =
      (releaseLocals (encodedPointStored t) 96#12).pc := congrArg (· + 4#64) pc
  have lastSP : (releaseLocals (encodedPointStored s) 96#12).sp =
      (releaseLocals (encodedPointStored t) 96#12).sp := congrArg (· + 96#64) sp
  have same : xs = ys := by
    rw [traceC, traceD, returnTraceShape left, returnTraceShape right,
      savedReturnWord left savedC, savedReturnWord right savedD, sameInputs.link, first, lastPC, lastSP]
  rw [← same] at runD ownD
  exact ⟨xs, runC, runD, ownC, ownD⟩

end Crypto.Ed25519.PointEncode.ARM64
