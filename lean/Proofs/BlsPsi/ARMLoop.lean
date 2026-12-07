import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi.ARMSelectPair
import Proofs.BlsPsi2.Layout
import Proofs.BlsG1Double.SelectMemory

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.BlsFp12Conjugate (copiedRegion prefix_valid prefix_subset)
open Crypto.BlsG1Double (later_read)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsPsi2.ARM64 (PlatformFrame keepX18)

structure CounterStep (s t : State) (count : Nat) : Prop where
  next : t.pc = if count = 1 then s.pc+8#64 else s.pc-36#64
  cnt : t.readReg64 .x15 = BitVec.ofNat 64 (count-1)
  mem : t.mem = s.mem
  stack : t.sp = s.sp
  active : t.status = s.status
  keeps : ∀ r, r ≠ .x15 → t.readReg64 r = s.readReg64 r

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem counter_step (s : State) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 18)
    (count : s.readReg64 .x15 = BitVec.ofNat 64 n) :
    CounterStep s (runDecoded [decrement,loopBack] s) n := by
  have v : s.regs.regs 15#5 = BitVec.ofNat 64 n := count
  interval_cases n <;>
    constructor <;>
    simp (config := {decide := true}) [decrement,loopBack,execute,runDecoded,execInstWithSvc,execAddSubImm,
      evalAddSub,ConditionHolds,State.advancePC,State.setPC,State.readReg,State.readReg64,
      State.writeReg,State.writeReg64,State.setPState,RegFile.read,RegFile.write,AddWithCarry64,
      v,BitVec.add_assoc,BitVec.sub_eq_add_neg]
  all_goals
    intro r h
    cases r with
    | gpr i =>
      have ne : i ≠ 15#5 := fun same => h (congrArg Reg.gpr same)
      simp (config := {decide := true}) [RegFile.read, ne]
    | sp => rfl
    | xzr => rfl

def selectionTrace (pc sp old src dst : Address) (n : Nat) : List InstructionObservation :=
  let event (i : Nat) (data : List DataAccess) :=
    (⟨pc + BitVec.ofNat 64 (4*i), pc + BitVec.ofNat 64 (4*(i+1)), sp, sp, data⟩ : InstructionObservation)
  [event 0 [⟨false,old,8⟩,⟨false,old+8#64,8⟩],
   event 1 [⟨false,src,8⟩,⟨false,src+8#64,8⟩],
   event 2 [], event 3 [], event 4 [], event 5 [], event 6 [], event 7 [],
   event 8 [⟨true,dst,8⟩,⟨true,dst+8#64,8⟩],
   event 9 [], ⟨pc+40#64, if n = 1 then pc+44#64 else pc, sp, sp, []⟩]

def selection : List Instr := selectPair ++ [decrement,loopBack]

structure Iteration (s t : State) (finite : Bool) (n : Nat) : Prop where
  next : t.pc = if n = 1 then s.pc+44#64 else s.pc
  counter : t.readReg64 .x15 = BitVec.ofNat 64 (n-1)
  memory : t.mem =
    (s.mem.write64 (s.readReg64 .x16)
      (s.mem.read64 (if finite then s.readReg64 .x14 else s.readReg64 .x13))).write64
      (s.readReg64 .x16+8#64) (s.mem.read64 ((if finite then s.readReg64 .x14 else s.readReg64 .x13)+8#64))
  stack : t.sp = s.sp
  active : t.status = s.status
  dst : t.readReg64 .x16 = s.readReg64 .x16+16#64
  old : t.readReg64 .x13 = s.readReg64 .x13+16#64
  src : t.readReg64 .x14 = s.readReg64 .x14+16#64
  mask : t.readReg64 .x22 = s.readReg64 .x22
  point : t.readReg64 .x19 = s.readReg64 .x19
  platform : PlatformFrame s t

set_option maxRecDepth 15000 in
theorem iteration (s : State) (finite : Bool) (mask : s.readReg64 .x22 = Crypto.BlsPsi2.finiteMask finite)
    (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 18) (count : s.readReg64 .x15 = BitVec.ofNat 64 n)
    (access : SelectPermits s) : Iteration s (runDecoded selection s) finite n := by
  let m := selectedWords s
  have splitRun : runDecoded selection s = runDecoded [decrement,loopBack] m := by
    rw [selection,run_append,select_pair s access]
  have after : CounterStep m (runDecoded [decrement,loopBack] m) n :=
    counter_step m n lo hi (show m.readReg64 .x15 = _ by exact count)
  rw [splitRun]
  refine ⟨?_,after.cnt,?_,after.stack,after.active,?_,?_,?_,?_,?_,?_⟩
  · rw [after.next,show m.pc = s.pc+36#64 from rfl]
    split <;> simp only [BitVec.add_assoc,BitVec.add_sub_cancel]
    rfl
  · rw [after.mem]
    change (s.mem.write64 (s.readReg64 .x16) (lowWord s)).write64 (s.readReg64 .x16+8#64) (highWord s) = _
    rw [low_finite mask,high_finite mask]
    cases finite <;> rfl
  · exact after.keeps .x16 (by decide)
  · exact after.keeps .x13 (by decide)
  · exact after.keeps .x14 (by decide)
  · exact after.keeps .x22 (by decide)
  · exact after.keeps .x19 (by decide)
  · have first : PlatformFrame s m := by
      rw [show m = runDecoded selectPair s from (select_pair s access).symm]
      exact Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 selectPair s (by decide +kernel)
    exact first.trans (Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 [decrement,loopBack] m (by decide +kernel))

end Crypto.BlsPsi.ARM64
