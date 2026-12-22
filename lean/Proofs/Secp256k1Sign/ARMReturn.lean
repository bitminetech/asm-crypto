import Proofs.Secp256k1Sign.Spills
import Proofs.Secp256k1Sign.ARMClosingCode

namespace Crypto.Secp256k1.Sign.ARM64

open SignImage.ARM64 (instructions)
open ECDH.ARM64 (keeps_status)
open Crypto.Poly1305.ARM64 (routineImage)
open Crypto.Secp256k1.PublicKey (valid orderWords)
open Crypto.HMACSHA256 (regionSlice_valid)

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_word restoreState restoreRegs
  savedRegister restored_register decodedEvents)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals leave_caller checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000


open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append restoreCode restore_code_events frameReturnEvents)
open Crypto.Poly1305.ARM64 (addImm release_locals)
open ECDH.ARM64 (run_append)

structure Restored (s u t : State) : Prop where
  status : t.readReg64 .x0 = u.readReg64 .x0
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : t.mem = u.mem
  live : t.status = .Running
  platform : t.readReg64 .x18 = u.readReg64 .x18

def returnPath (a : Slots) := dispatch a ++ closing

structure Completed (a : Slots) (s u t : State) : Prop where
  output : Delivered u.mem t.mem (s.readReg64 .x2) (t.readReg64 .x0) (Sign.finish a.value)
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18

structure ReturnReady (s u : State) : Prop where
  stack : u.sp = s.sp - 1104#64
  out : u.readReg64 .x21 = s.readReg64 .x2
  platform : u.readReg64 .x18 = s.readReg64 .x18
  kept : Spills (framed s).mem u.mem (s.sp - 96#64) (u.readReg64 .x21) 96

attribute [local irreducible] runDecoded

private theorem readable_spills {base dst : BitVec 64} {s u : State} (c : Initial base s)
    (stack : u.sp = s.sp - 1104#64) (kept : Spills (framed s).mem u.mem (s.sp - 96#64) dst 96)
    (i : Fin 12) : u.mem.canRead (u.sp + 1008#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have frameAt : u.sp + 1008#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  rw [frameAt,kept.readable _ (by have := i.isLt; omega)]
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

theorem restore_result {base dst : BitVec 64} {s u : State} (c : Initial base s)
    (stack : u.sp = s.sp - 1104#64) (live : u.status = .Running)
    (kept : Spills (framed s).mem u.mem (s.sp - 96#64) dst 96) :
    Restored s u (runDecoded closing u) := by
  have frameAt : u.sp + 1008#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((u.sp + 1008#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable := readable_spills c stack kept
  have serial : runDecoded closing u = restoreState (releaseLocals u 1008) 96#64 :=
    leave_caller u 1008 aligned readable
  have atSaved (i : Fin 12) :
      u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [kept.read _ (by have := i.isLt; omega), (framed_effect c).memory, frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  constructor
  · rw [serial, keeps_status]
    rfl
  · rw [serial]
    change u.mem.read64 (u.sp + 1008#64 + 8#64) = _
    rw [frameAt]
    exact atSaved ⟨1, by decide⟩
  · rw [serial]
    change u.sp + 1008#64 + 96#64 = s.sp
    rw [frameAt]
    exact BitVec.sub_add_cancel _ _
  · intro i
    rw [serial, restored_register]
    change u.mem.read64 (u.sp + 1008#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [frameAt]
    exact atSaved i
  · rw [serial]; rfl
  · rw [serial]; exact live
  · rw [serial]
    simp (config := {decide := true}) [restoreState,restoreRegs,State.readReg64,State.writeReg64,
      State.setPC,RegFile.read,RegFile.write,releaseLocals,State.advancePC]

private theorem release_event (s : State) :
    instructionObservation (addImm .sp .sp 1008) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 1008#64, []⟩ := by
  change (⟨s.pc, (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 1008) s).pc, s.sp,
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 1008) s).sp, []⟩ : InstructionObservation) = _
  rw [release_locals]
  rfl

private theorem caller_return_events {base dst : BitVec 64} {s t : State}
    (c : Initial base s) (kept : Spills (framed s).mem t.mem (s.sp - 96#64) dst 96)
    (stack : t.sp = s.sp - 1104#64)
    (returns : (runDecoded (callerLeave 1008) t).pc = s.readReg64 .lr) :
    decodedEvents (callerLeave 1008) t =
      ⟨t.pc, t.pc + 4#64, t.sp, t.sp + 1008#64, []⟩ ::
        frameReturnEvents (t.pc + 4#64) (t.sp + 1008#64) 96#64 (s.readReg64 .lr) := by
  have frameAt : t.sp + 1008#64 = s.sp - 96#64 := by rw [stack]; bv_omega
  have aligned : ((t.sp + 1008#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  have readable := readable_spills c stack kept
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


attribute [local irreducible] decodedEvents

theorem return_effect {base s u a} (c : Initial base s) (h : AtExit a u) (r : ReturnReady s u) :
    Completed a s u (runDecoded (returnPath a) u) := by
  have d := dispatch_effect h
  have z := restore_result c (d.stack.trans r.stack) d.live (r.kept.after d.result)
  rw [returnPath,run_append]
  refine ⟨?_,z.pc,z.stack,z.saved,z.live,z.platform.trans (d.platform.trans r.platform)⟩
  rw [z.memory,z.status,← r.out]
  exact d.result

theorem return_replay {os base s u a} (c : Initial base s) (h : AtExit a u) (r : ReturnReady s u)
    (pc : u.pc = base + 0x4f8#64) (code : (program os base ()).CodeLoaded u.mem) :
    LinkedExecution (program os base) u (decodedEvents (returnPath a) u) (runDecoded (returnPath a) u) := by
  have d := dispatch_effect h
  have path := dispatch_replay h pc code
  have z := restore_result c (d.stack.trans r.stack) d.live (r.kept.after d.result)
  have q : (runDecoded (dispatch a) u).pc = base + 1448#64 := by rw [d.pc,pc,BitVec.add_assoc]; rfl
  obtain ⟨_,side⟩ := fragment_replay (closing_checked os) q (path.keeps_code code) z.live
  have last := replay_linked (imageAt := program os base) (routine := ()) side
    (checkStraightLine_permitted (closing_checked os))
  rw [side.decoded_events] at last
  rw [returnPath,decodedEvents_append,run_append]
  exact path.append last

theorem return_public {base s t u v a b} (c : Initial base s) (d : Initial base t)
    (hs : AtExit a u) (ht : AtExit b v) (rs : ReturnReady s u) (rt : ReturnReady t v)
    (pc : u.pc = v.pc) (sp : u.sp = v.sp) (pool : u.readReg64 .x26 = v.readReg64 .x26)
    (out : u.readReg64 .x21 = v.readReg64 .x21) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    decodedEvents (returnPath a) u = decodedEvents (returnPath b) v := by
  have x := dispatch_effect hs
  have y := dispatch_effect ht
  have left := (return_effect c hs rs).pc
  have right := (return_effect d ht rt).pc
  rw [returnPath,run_append] at left right
  rw [returnPath,returnPath,decodedEvents_append,decodedEvents_append,(dispatch_public hs ht pc sp pool out same).2,
    closing,caller_return_events c (rs.kept.after x.result) (x.stack.trans rs.stack) left,
    caller_return_events d (rt.kept.after y.result) (y.stack.trans rt.stack) right,
    x.pc,y.pc,x.stack,y.stack,pc,sp,lr]

private theorem return_cost (z : Slots) (s : State) : (decodedEvents (returnPath z) s).length ≤ 1024 := by
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_length,returnPath,dispatch]
  split <;> try split
  all_goals decide +kernel

theorem linked_return_pair {os base s t u v a b}
    (c : Initial base s) (d : Initial base t) (hs : AtExit a u) (ht : AtExit b v)
    (rs : ReturnReady s u) (rt : ReturnReady t v)
    (ps : u.pc = base + 0x4f8#64) (pt : v.pc = base + 0x4f8#64)
    (ls : (program os base ()).CodeLoaded u.mem) (lt : (program os base ()).CodeLoaded v.mem)
    (sp : s.sp = t.sp) (pool : u.readReg64 .x26 = v.readReg64 .x26)
    (out : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    ∃ events, LinkedExecution (program os base) u events (runDecoded (returnPath a) u) ∧
      LinkedExecution (program os base) v events (runDecoded (returnPath b) v) ∧
      events.length ≤ 1024 ∧ Completed a s u (runDecoded (returnPath a) u) ∧ Completed b t v (runDecoded (returnPath b) v) := by
  have x := return_replay c hs rs ps ls
  have y := return_replay d ht rt pt lt
  rw [return_public c d hs ht rs rt (ps.trans pt.symm) (by rw [rs.stack,rt.stack,sp]) pool
    (by rw [rs.out,rt.out,out]) lr same] at x
  exact ⟨_,x,y,return_cost b v,return_effect c hs rs,return_effect d ht rt⟩

end Crypto.Secp256k1.Sign.ARM64
