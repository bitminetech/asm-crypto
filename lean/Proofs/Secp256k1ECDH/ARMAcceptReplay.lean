import Proofs.Secp256k1ECDH.ARMSerializeReplay

namespace Crypto.Secp256k1.ECDH.ARM64
open Crypto.Secp256k1.PublicKey (valid encode)

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word restoreState savedRegister restored_register decodedEvents)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals leave_caller routineImage checkStraightLine)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.P256.PointLoad (read_word_on)

set_option maxRecDepth 23000
set_option maxHeartbeats 2000000

structure Accepted (s t : State) (bytes : Vector UInt8 33) : Prop where
  status : t.readReg64 .x0 = 0#64
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  output : ∀ i : Fin 33, t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec
  outside : ∀ p, ¬(frame s).Contains p → ¬(Crypto.Secp256k1.ECDH.ARM64.output s).Contains p →
    t.mem.cells p = s.mem.cells p
  live : t.status = .Running

theorem accept_returns {base : BitVec 64} {s t : State} {xy : Nat × Nat} {prior : List InstructionObservation}
    [Prefix s] (c : Entry base s) (path : LinkedExecution (imagesAt base) s prior t) (ready : Serialized base s t xy) :
    LinkedExecution (imagesAt base) t (decodedEvents (callerLeave 288) t) (runDecoded (callerLeave 288) t) ∧
      Accepted s (runDecoded (callerLeave 288) t) (encode xy) := by
  have frameAt : t.sp + 288#64 = s.sp - 96#64 := by rw [ready.sp]; bv_omega
  have aligned : ((t.sp + 288#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have rights := run_keeps_rights path
  have readable (i : Fin 12) : t.mem.canRead (t.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameAt]
    apply rights.read
    have fits : 1216 + 8 * i.val + 8 ≤ (frame s).bytes := by
      change 1216 + 8 * i.val + 8 ≤ 1312
      have := i.isLt
      omega
    have access := caller_region_read _ _ c.frameRead.valid c.frameRead.read _ _ fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at access
    change s.mem.canRead ((frame s).base + 1216#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at access
    rw [show (frame s).base + 1216#64 = s.sp - 96#64 from spills_base s] at access
    exact access
  have returned : runDecoded (callerLeave 288) t = restoreState (releaseLocals t 288) 96#64 :=
    leave_caller _ _ aligned readable
  have atSaved (i : Fin 12) : t.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    have valid : (spills s).Valid := regionSlice_valid _ 1216 96 c.frameRead.valid (by change 1312 ≤ 1312; decide)
    have fits : 8 * i.val + 8 ≤ (spills s).bytes := by
      change 8 * i.val + 8 ≤ 96
      have := i.isLt
      omega
    have equality := read_word_on valid ready.spills _ fits
    rw [spills_base] at equality
    rw [equality, (framed_effect c.toInitial).memory, frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have actual : Accepted s (runDecoded (callerLeave 288) t) (encode xy) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [returned, keeps_status]
      exact ready.status
    · rw [returned]
      change t.mem.read64 (t.sp + 288#64 + 8#64) = _
      rw [frameAt]
      exact atSaved ⟨1, by decide⟩
    · rw [returned]
      change t.sp + 288#64 + 96#64 = s.sp
      rw [frameAt]
      exact BitVec.sub_add_cancel _ _
    · intro i
      rw [returned, restored_register]
      change t.mem.read64 (t.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) = _
      rw [frameAt]
      exact atSaved i
    · intro i
      rw [returned]
      exact ready.bytes i
    · intro p offFrame offOutput
      rw [returned]
      exact (ready.outside p offOutput).resolve_right offFrame
    · rw [returned]
      exact ready.live
  have checked : checkStraightLine (routineImage ECDHImage.ARM64.instructions) 236 (callerLeave 288) = true := by
    decide +kernel
  exact ⟨fragment checked ready.pc (path.keeps_code (c.loaded .main)) actual.live, actual⟩

theorem accepted_replay {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (lit : TableValues base s)
    (place : Placement base s) (yes : valid (inputValue s) = true) :
    ∃ t trace bytes, LinkedExecution (imagesAt base) s trace t ∧ Accepted s t bytes ∧
      derive (initialKey s) (inputValue s) = .shared bytes ∧ trace.length ≤ LiftX.ARM64.stepBound + 4581600 := by
  obtain ⟨m, me, mp, mr, mBound⟩ := run_mul c lit yes
  have start := (mul_call_replay c yes).append mp
  obtain ⟨a, ae, ap, ar, aBound⟩ := run_affine c lit place yes start mr
  have early := start.append ap
  obtain ⟨sp, sr⟩ := serialize_result c early ar
  obtain ⟨ep, result⟩ := accept_returns c (early.append sp) sr
  refine ⟨_, _, _, ((early.append sp).append ep), result, ?_, ?_⟩
  · rw [derive_eq,c.peer]; simp only [yes, if_true]; rfl
  · simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    change (prefixEvents s).length + gate.length + setupMul.length +
      (Child.multiply.events (mulPrepared s)).length + me.length +
      ((Child.affine.events m).length + ae.length) + successCode.length + (callerLeave 288).length ≤ LiftX.ARM64.stepBound + 4581600
    have mCall : (Child.multiply.events (mulPrepared s)).length = 4 := by
      simp only [Child.events, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
      rfl
    have aCall : (Child.affine.events m).length = 3 := by
      simp only [Child.events, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
      rfl
    rw [mCall, aCall]
    have wrapperLength : gate.length + setupMul.length + successCode.length + (callerLeave 288).length ≤ 85 := by
      decide +kernel
    have := c.count
    omega

end Crypto.Secp256k1.ECDH.ARM64
