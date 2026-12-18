import Proofs.BlsXmd.ARMMix
import Proofs.BlsXmd.ARMClip

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.HMACSHA256.ARM64 (decodedEvents_append)
open Crypto.Poly1305.ARM64 (Replay run_append)

def incCode : List Instr := [plus .x27 .x27 1]
def jumpCode : List Instr := [.b (-192#64)]
def incremented (s : CPU) :=
  (s.writeReg64 .x27 (s.readReg64 .x27+1#64)).advancePC

theorem next_code : nextBlock = incCode ++ mixCode 4 ++ jumpCode := by decide +kernel

theorem inc_step (s : CPU) : runDecoded incCode s = incremented s := by
  simp (config := {decide := true}) [incCode,plus,runDecoded,incremented,execInstWithSvc,
    execAddSubImm,evalAddSub,Arm64.State.readReg,Arm64.State.writeReg,addWithCarry64_add]

theorem inc_events (s : CPU) : decodedEvents incCode s = [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩] := by
  simp (config := {decide := true}) [incCode,plus,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,Arm64.State.readReg,
    Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC]

def mixedState (s : CPU) := runDecoded (mixCode 4) (incremented s)
def repeatState (s : CPU) := (mixedState s).setPC ((mixedState s).pc + (-192#64))

def repeatEvents (s : CPU) :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩] ++
    mixTrace (s.pc+4) s.sp (s.readReg64 .x22) (s.readReg64 .x26) 4 ++
    [⟨s.pc+68,s.pc+(-124#64),s.sp,s.sp,[]⟩]

variable {s : CPU} {base : Address}

theorem incremented_rights (h : XorRights s) : XorRights (incremented s) := by
  refine ⟨?_,h.apart⟩
  intro i hi
  have g := h.grants i hi
  exact ⟨g.first,g.last,g.dest⟩

theorem mixed_pc (h : XorRights s) : (mixedState s).pc = s.pc + 68#64 := by
  have q := (mix_run (incremented_rights h) 4 (by decide)).1.pc
  change (mixedState s).pc = s.pc + 4#64 + BitVec.ofNat 64 (16*4) at q
  rw [q,BitVec.add_assoc]
  rfl

theorem repeat_step (s : CPU) : runDecoded nextBlock s = repeatState s := by
  rw [next_code,run_append,run_append,inc_step]
  rfl

theorem branch_events (t : CPU) (off : Address) : decodedEvents [.b off] t =
    [⟨t.pc,t.pc+off,t.sp,t.sp,[]⟩] := by rfl

theorem jump_fields (t : CPU) (pc : Address) :
    (t.setPC pc).status = t.status ∧ (t.setPC pc).pc = pc ∧
    (t.setPC pc).mem = t.mem ∧ (t.setPC pc).readReg64 .x27 = t.readReg64 .x27 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem repeat_events (h : XorRights s) : decodedEvents nextBlock s = repeatEvents s := by
  rw [next_code,decodedEvents_append,decodedEvents_append,inc_events,run_append,inc_step,
    (mix_run (incremented_rights h) 4 (by decide)).2]
  have endStep : decodedEvents jumpCode (mixedState s) =
      [⟨s.pc+68,s.pc+(-124#64),s.sp,s.sp,[]⟩] := by
    have sp : (mixedState s).sp = s.sp := (mix_run (incremented_rights h) 4 (by decide)).1.stack
    rw [jumpCode,branch_events,mixed_pc h,sp,BitVec.add_assoc]
    rfl
  unfold mixedState at endStep
  rw [endStep]
  rfl

theorem repeat_replay (image : Image) (rights : XorRights s)
    (pc : s.pc = addr base 492) (loaded : (programAt (routine image) base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    Replay (programAt (routine image) base) s nextBlock (repeatEvents s) (repeatState s) ∧
    (repeatState s).pc = addr base 368 := by
  have run := fragment (loop_exact image).1 pc loaded (by
    rw [repeat_step, repeatState,(jump_fields _ _).1]
    unfold mixedState
    exact (mix_run (incremented_rights rights) 4 (by decide)).1.live.trans live)
  rw [repeat_step,repeat_events rights] at run
  refine ⟨run,?_⟩
  rw [repeatState,(jump_fields _ _).2.1,mixed_pc rights,pc,addr,addr,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem repeat_data (rights : XorRights s) (seed suffix : ByteArray) (i : Nat)
    (size : seed.size = 32) (first : Holds s.mem (s.readReg64 .x22) seed)
    (digest : Holds s.mem (s.readReg64 .x22+32#64)
      (EthLib.Cryptography.Hash.Sha256.hash (preimage seed suffix i)))
    (index : s.readReg64 .x27 = BitVec.ofNat 64 (i+1)) :
    Holds (repeatState s).mem (s.readReg64 .x26) (previous seed suffix (i+1)) ∧
    (repeatState s).readReg64 .x27 = BitVec.ofNat 64 (i+1+1) := by
  have rights' := incremented_rights rights
  rw [repeatState,(jump_fields _ _).2.2.1,(jump_fields _ _).2.2.2,mixedState]
  refine ⟨mix_bytes rights' seed suffix i size first digest,?_⟩
  have same := (mix_run rights' 4 (by decide)).1.other .x27 (by decide) (by decide)
  rw [same]
  change s.readReg64 .x27 + 1#64 = _
  rw [index,BitVec.ofNat_add (i+1) 1]

#print axioms next_code
#print axioms inc_step
#print axioms inc_events
#print axioms incremented_rights
#print axioms mixed_pc
#print axioms repeat_step
#print axioms branch_events
#print axioms jump_fields
#print axioms repeat_events
#print axioms repeat_replay
#print axioms repeat_data

end Crypto.BlsXmd.ARM64
