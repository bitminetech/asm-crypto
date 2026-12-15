import Proofs.Secp256k1Decompress.ARMResult

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 510000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad (read_word_on)
open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation caller_region_read)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals leave_caller addImm release_locals)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word restoreState restoreRegs savedRegister
  restored_register decodedEvents restoreCode restore_code_events frameReturnEvents)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)

theorem keeps_status (s : State) :
    (restoreState s 96#64).readReg64 .x0 = s.readReg64 .x0 := by
  simp (config := {decide := true}) [restoreState, restoreRegs, State.readReg64, State.writeReg64,
    State.writeReg, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x20, Reg.x21,
    Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28, Reg.x29, Reg.lr]

def exitEvents (pc stack link : BitVec 64) : List InstructionObservation :=
  ⟨pc, pc + 4#64, stack, stack + 160#64, []⟩ ::
    frameReturnEvents (pc + 4#64) (stack + 160#64) 96#64 link

private theorem leave_events (s : State) (aligned : ((s.sp + 160#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 160#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents leave s = exitEvents s.pc s.sp (s.mem.read64 (s.sp + 160#64 + 8#64)) := by
  have one : Arm64.execInstWithSvc Arm64.noSyscalls (addImm .sp .sp 160) s = releaseLocals s 160 :=
    release_locals s 160
  have observation : instructionObservation (addImm .sp .sp 160) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 160#64, []⟩ := by
    unfold instructionObservation
    rw [one]
    rfl
  change decodedEvents (addImm .sp .sp 160 :: restoreCode 96#64) s = _
  have frameAligned : (releaseLocals s 160).spAligned = true := aligned
  have frameReadable : ∀ i : Fin 12, (releaseLocals s 160).mem.canRead
      ((releaseLocals s 160).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := readable
  rw [decodedEvents, observation, one, restore_code_events _ _ frameAligned frameReadable]
  rfl


structure SamePublic (s t : State) : Prop where
  stack : s.sp = t.sp
  input : (inputBuffer s).base = (inputBuffer t).base
  output : (outputBuffer s).base = (outputBuffer t).base
  bytes : inputBytes s = inputBytes t
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.local_eq {s t : State} (same : SamePublic s t) :
    (localsArea s).base = (localsArea t).base := by
  rw [local_base,local_base,same.stack]

structure Returned (s u t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  memory : t.mem = u.mem
  status : t.readReg64 .x0 = u.readReg64 .x0
  live : t.status = .Running

theorem Invocation.restore {base : BitVec 64} {s : State} (c : Invocation base s)
    {u : State} {trace} (path : LinkedExecution (imagesAt base) s trace u) (d : Result base s u) :
    Returned s u (runDecoded leave u) ∧
      decodedEvents leave u = exitEvents u.pc u.sp (s.readReg64 .lr) := by
  have frameAt : u.sp + 160#64 = s.sp - 96#64 := by rw [d.stack,local_base]; bv_omega
  have aligned : ((u.sp + 160#64) &&& 15#64 == 0#64) = true := by
    rw [frameAt]
    exact beq_iff_eq.mpr (mask_aligned _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 96 c.stackAlignment
      (by decide) (by have := c.stackAvailable; omega)))
  have fit (i : Fin 12) : 8 * i.val + 8 ≤ (savedArea s).bytes := by
    change 8 * i.val + 8 ≤ 96
    omega
  have rd := retains_readable path _ c.stackRead
  have readable (i : Fin 12) : u.mem.canRead (u.sp + 160#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frameAt,← saved_base]
    exact caller_region_read _ _ c.saved_valid (fun p h => rd.read _ (c.saved_inside p h)) _ _ (fit i)
  have returned : runDecoded leave u = restoreState (releaseLocals u 160) 96#64 :=
    leave_caller _ _ aligned readable
  have saved (i : Fin 12) : u.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    have eq := read_word_on c.saved_valid d.spills _ (fit i)
    rw [saved_base] at eq
    rw [eq,c.saved.memory,frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  refine ⟨?_,?_⟩
  · rw [returned]
    refine ⟨?_,?_,?_,rfl,keeps_status _,d.live⟩
    · change u.mem.read64 (u.sp + 160#64 + 8#64) = _
      rw [frameAt]
      exact saved ⟨1,by decide⟩
    · change u.sp + 160#64 + 96#64 = _
      rw [frameAt,BitVec.sub_add_cancel]
    · intro i
      rw [restored_register]
      change u.mem.read64 (u.sp + 160#64 + BitVec.ofNat 64 (8 * i.val)) = _
      rw [frameAt]
      exact saved i
  · rw [leave_events u aligned readable,frameAt]
    exact congrArg (exitEvents u.pc u.sp) (saved ⟨1,by decide⟩)

end Crypto.Secp256k1.Decompress.ARM64
