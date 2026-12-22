import Proofs.Secp256k1Sign.ARMRejected

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restoreState
  restore_code_events frameReturnEvents frameEnterEvents enteredState enter_code save_code_events)
open Crypto.Poly1305.ARM64 (callerLeave addImm releaseLocals release_locals leave_caller callerEnter
  subImm reserveLocals reserve_locals)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

private theorem frame_event {base : BitVec 64} {s : State} (c : Initial base s) :
    decodedEvents (callerEnter 1008) s = frameEnterEvents s.pc s.sp 96#64 ++
      [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 1104#64, []⟩] := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c),
    enter_code _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
  change frameEnterEvents s.pc s.sp 96#64 ++ [instructionObservation (subImm .sp .sp 1008) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 1008) (enteredState s 96#64)).pc,
     (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 1008) (enteredState s 96#64)).sp, []⟩] = _
  rw [reserve_locals]
  have p : (reserveLocals (enteredState s 96#64) 1008).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    bv_omega
  have sp : (reserveLocals (enteredState s 96#64) 1008).sp = s.sp - 1104#64 := by
    change s.sp - 96#64 - 1008#64 = _
    bv_omega
  rw [p, sp]
  rfl

private theorem release_event (s : State) :
    instructionObservation (addImm .sp .sp 1008) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 1008#64, []⟩ := by
  change (⟨s.pc, (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 1008) s).pc, s.sp,
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 1008) s).sp, []⟩ : InstructionObservation) = _
  rw [release_locals]
  rfl

private theorem caller_return_events {base : BitVec 64} {s t : State}
    (c : Initial base s) (mem : t.mem = (framed s).mem)
    (stack : t.sp = s.sp - 1104#64)
    (returns : (runDecoded (callerLeave 1008) t).pc = s.readReg64 .lr) :
    decodedEvents (callerLeave 1008) t =
      ⟨t.pc, t.pc + 4#64, t.sp, t.sp + 1008#64, []⟩ ::
        frameReturnEvents (t.pc + 4#64) (t.sp + 1008#64) 96#64 (s.readReg64 .lr) := by
  have frameAt : t.sp + 1008#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((t.sp + 1008#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable (i : Fin 12) : t.mem.canRead (t.sp + 1008#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameAt, mem]
    apply frame_can_read c
    have fits : 1008 + 8 * i.val + 8 ≤ (frame s).bytes := by
      change 1008 + 8 * i.val + 8 ≤ 1104
      have := i.isLt
      omega
    have access := caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
    change s.mem.canRead ((frame s).base + 1008#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at access
    rw [show (frame s).base + 1008#64 = s.sp - 96#64 from spills_base s] at access
    exact access
  have returned : runDecoded (callerLeave 1008) t = restoreState (releaseLocals t 1008) 96#64 :=
    leave_caller _ _ aligned readable
  have link : (releaseLocals t 1008).mem.read64 ((releaseLocals t 1008).sp + 8#64) =
      s.readReg64 .lr := by
    rw [returned] at returns
    exact returns
  change instructionObservation (addImm .sp .sp 1008) t ::
    decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 1008) t) = _
  have outAligned : (releaseLocals t 1008).spAligned = true := aligned
  have outReadable (i : Fin 12) : (releaseLocals t 1008).mem.canRead
      ((releaseLocals t 1008).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable i
  rw [release_event, release_locals, restore_code_events _ _ outAligned outReadable, link]
  rfl


private theorem pointers_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents pointers s = decodedEvents pointers t := by
  simp (config := {decide := true}) [pointers, move, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execLogicalShift, evalLogical, State.writeReg, State.writeReg64,
    State.setPC, State.advancePC, pc, sp]

private theorem key_ready {s : State} (a : Ready s) : Ready (loaded .key s) :=
  ⟨a.live, by rw [loaded_order]; exact a.readable, by rw [loaded_order]; exact a.table⟩

private theorem key_trace {s t : State} (a : Ready s) (b : Ready t)
    (ks : Reads s.mem (s.readReg64 .x19)) (kt : Reads t.mem (t.readReg64 .x19))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (key : s.readReg64 .x19 = t.readReg64 .x19)
    (base : loadAt s = loadAt t)
    (same : valid (Crypto.Kzg.FrFromDigest.digestValue (Crypto.Kzg.FrFromDigest.digestAt s.mem (s.readReg64 .x19))) =
      valid (Crypto.Kzg.FrFromDigest.digestValue (Crypto.Kzg.FrFromDigest.digestAt t.mem (t.readReg64 .x19)))) :
    decodedEvents (loadInput .key ++ gate) s = decodedEvents (loadInput .key ++ gate) t := by
  have start : PublicRegisters [Source.key.index] s t := by
    refine ⟨pc, sp, ?_⟩
    intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact key
  have pub : PublicRegisters [26] (loaded .key s) (loaded .key t) := by
    refine ⟨congrArg (· + 24#64) pc, sp, ?_⟩
    intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact (loaded_order .key s).trans (base.trans (loaded_order .key t).symm)
  have choose : valid (limbs (loaded .key s)).value = valid (limbs (loaded .key t)).value := by
    rw [loaded_limbs, loaded_limbs, Crypto.Kzg.FrFromDigest.digest_words_value,
      Crypto.Kzg.FrFromDigest.digest_words_value]
    exact same
  rw [decodedEvents_append, decodedEvents_append, input_public .key start a.live b.live ks kt,
    load_effect .key s ks, load_effect .key t kt, gate_public pub (key_ready a) (key_ready b) choose]

attribute [local irreducible] runDecoded decodedEvents

theorem prefix_public {base : BitVec 64} {s t : State} (c : Initial base s) (d : Initial base t)
    (sp : s.sp = t.sp) (key : s.readReg64 .x0 = t.readReg64 .x0)
    (same : valid (inputValue s) = valid (inputValue t)) :
    decodedEvents prefixCode s = decodedEvents prefixCode t := by
  have fs := framed_effect c
  have ft := framed_effect d
  have pc := c.pc.trans d.pc.symm
  have front := pointers_public (fs.pc.trans ((congrArg (· + 32#64) pc).trans ft.pc.symm))
    (fs.stack.trans ((congrArg (· - 1104#64) sp).trans ft.stack.symm))
  have ps := pointed_effect c
  have pt := pointed_effect d
  obtain ⟨a,ka⟩ := pointed_ready c
  obtain ⟨b,kb⟩ := pointed_ready d
  have back := key_trace a b ka kb (ps.pc.trans pt.pc.symm)
    (ps.stack.trans ((congrArg (· - 1104#64) sp).trans pt.stack.symm))
    (ps.key.trans (key.trans pt.key.symm)) (ps.table.trans pt.table.symm)
    (by rw [original_key c, original_key d, same])
  unfold pointed framed at back
  unfold framed at front
  rw [prefixCode, List.append_assoc opening, decodedEvents_append _ _ s, decodedEvents_append _ _ t,
    opening, run_append, run_append, back, decodedEvents_append _ pointers s,
    decodedEvents_append _ pointers t, front, frame_event c, frame_event d, pc, sp]

theorem rejected_pair (os) {base : BitVec 64} {s t : State} (c : Initial base s) (d : Initial base t)
    (cs : (program os base ()).CodeLoaded s.mem) (ct : (program os base ()).CodeLoaded t.mem)
    (sp : s.sp = t.sp) (key : s.readReg64 .x0 = t.readReg64 .x0) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (badS : valid (inputValue s) = false) (badT : valid (inputValue t) = false) :
    ∃ events, LinkedExecution (program os base) s events (rejected s) ∧
      LinkedExecution (program os base) t events (rejected t) ∧
      events.length ≤ 1024 ∧ Rejected s (rejected s) ∧ Rejected t (rejected t) := by
  obtain ⟨left,rs⟩ := rejected_replay os c cs badS
  obtain ⟨right,rt⟩ := rejected_replay os d ct badT
  have gs := decision c
  have gt := decision d
  have peq := (rejected_returns c badS).1.trans (rejected_returns d badT).1.symm
  have seq : (tested s).sp = (tested t).sp := by rw [gs.stack,gt.stack,sp]
  have close : decodedEvents closing (tested s) = decodedEvents closing (tested t) := by
    rw [closing, caller_return_events c gs.memory gs.stack rs.pc,
      caller_return_events d gt.memory gt.stack rt.pc, peq, seq, lr]
  rw [← prefix_public c d sp key (badS.trans badT.symm), ← close] at right
  exact ⟨_, left, right, by rw [List.length_append,Crypto.HMACSHA256.ARM64.decodedEvents_length,Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel, rs, rt⟩

end Crypto.Secp256k1.Sign.ARM64
