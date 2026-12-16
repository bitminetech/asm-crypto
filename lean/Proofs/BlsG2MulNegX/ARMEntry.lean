import Proofs.BlsG2MulNegX.ARMLinked
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State Instr)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2MulNegXImage
open Crypto.HMACSHA256.ARM64 (enter_code frameMem enteredState)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_codeLoaded checkStraightLine
  fragment_replay checkStraightLine_permitted run_append decodeAt)

open Crypto.ARM64.Linked (Operation)

theorem fragment {base : BitVec 64} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine program off code = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded s.mem) (live : (runDecoded code s).status = .Running) :
    LinkedExecution base s (decodedEvents code s) (runDecoded code s) := by
  obtain ⟨_, ran⟩ := fragment_replay checked pc loaded live
  exact ran.decoded_events ▸ replay_linked (routine := .wrapper) ran (checkStraightLine_permitted checked)

theorem site {base : BitVec 64} {s : State} {off : Nat} {op : Instr}
    (checked : decodeAt program off = some op) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (loaded : (program base).CodeLoaded s.mem)
    (form : Operation op) (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution base s [instructionObservation op s] (execute op s) := by
  have fetched : (program base).fetch s.pc = some op := by
    have atSite : (s.pc - base).toNat = off := by
      rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact checked
  exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := fun which : Image => which.program base) (routine := Image.wrapper) form live fetched
    (Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded fetched) (.nil _ next)

structure Started (s t : State) : Prop where
  pc : t.pc = s.pc+44#64
  live : t.status = s.status
  stack : t.sp = s.sp-96#64
  memory : t.mem = frameMem s 96#64
  src : t.readReg64 .x0 = s.readReg64 .x0
  key : t.readReg64 .x1 = s.pc + BitVec.ofInt 64 arm64ParameterDelta
  dst : t.readReg64 .x2 = s.readReg64 .x1
  pos : t.readReg64 .x19 = s.readReg64 .x1
  neg : t.readReg64 .x20 = s.readReg64 .x2

theorem start_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * i.1)) 8 = true) :
    Started s (runDecoded start s) := by
  unfold start
  rw [run_append,enter_code _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [enteredState,runDecoded,arm64ParameterDelta,
      Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setMem,State.setPC,
      State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc]

def headEvents (s : State) :=
  decodedEvents start s ++ [instructionObservation mulJump (runDecoded start s)]
def middleEvents (s : State) :=
  decodedEvents middle s ++ [instructionObservation negJump (runDecoded middle s)]

def headTrace (s t : State) :=
  decodedEvents start s ++ [instructionObservation mulJump t]

private theorem jump_mul {base : Word} {s t : State} (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (x : Started s t)
    (run : LinkedExecution base s (decodedEvents start s) t) :
    let u := runDecoded [mulJump] t
    LinkedExecution base s (headTrace s t) u ∧ u.pc = mulBase base ∧
    u.readReg64 .lr = base + 48#64 ∧ u.status = .Running ∧ u.sp = s.sp-96#64 ∧
    u.mem = frameMem s 96#64 ∧ u.readReg64 .x0 = s.readReg64 .x0 ∧
    u.readReg64 .x1 = base + BitVec.ofInt 64 arm64ParameterDelta ∧
    u.readReg64 .x2 = s.readReg64 .x1 ∧ u.readReg64 .x19 = s.readReg64 .x1 ∧
    u.readReg64 .x20 = s.readReg64 .x2 := by
  have running := x.live.trans live
  have atJump : t.pc = base + 44#64 := by rw [x.pc,pc]
  have jump := site checked.2.1 atJump (by decide) (run.keeps_code loaded) (.call _) running running
  refine ⟨run.append jump, ?_, ?_, running, x.stack, x.memory, x.src, x.key.trans (by rw [pc]), x.dst, x.pos, x.neg⟩
  · change t.pc + BitVec.ofInt 64 (arm64MulDelta-44) = _
    rw [atJump,BitVec.add_assoc]
    rfl
  · change t.pc + 4#64 = _
    rw [atJump,BitVec.add_assoc]
    rfl

structure FirstCall (base : Word) (s u : State) : Prop where
  path : LinkedExecution base s (headEvents s) u
  pc : u.pc = mulBase base
  link : u.readReg64 .lr = base + 48#64
  live : u.status = .Running
  stack : u.sp = s.sp-96#64
  memory : u.mem = frameMem s 96#64
  src : u.readReg64 .x0 = s.readReg64 .x0
  key : u.readReg64 .x1 = base + BitVec.ofInt 64 arm64ParameterDelta
  dst : u.readReg64 .x2 = s.readReg64 .x1
  pos : u.readReg64 .x19 = s.readReg64 .x1
  neg : u.readReg64 .x20 = s.readReg64 .x2

theorem enter_mul {base : Word} {s : State} (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) (x : Started s (runDecoded start s)) :
    FirstCall base s (first s) := by
  have running := x.live.trans live
  have run := fragment checked.1 (by simp [pc]) loaded running
  obtain ⟨path,entry,link,live',stack,memory,src,key,dst,pos,neg⟩ := jump_mul pc live loaded x run
  exact ⟨path,entry,link,live',stack,memory,src,key,dst,pos,neg⟩

structure SecondCall (base : Word) (s u : State) : Prop where
  path : LinkedExecution base s (middleEvents s) u
  pc : u.pc = negBase base
  link : u.readReg64 .lr = base + 60#64
  live : u.status = .Running
  stack : u.sp = s.sp
  memory : u.mem = s.mem
  src : u.readReg64 .x0 = s.readReg64 .x19
  dst : u.readReg64 .x1 = s.readReg64 .x20

theorem enter_neg {base : Word} {s : State} (pc : s.pc = base+48#64) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) : SecondCall base s (second s) := by
  have run := fragment checked.2.2.1 pc loaded live
  have atJump : (runDecoded middle s).pc = base + 56#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have jump := site checked.2.2.2.1 atJump (by decide) (run.keeps_code loaded) (.call _) live live
  refine ⟨run.append jump, ?_, ?_, live, rfl, rfl, ?_, ?_⟩
  · change (runDecoded middle s).pc + BitVec.ofInt 64 (arm64NegDelta-56) = _
    rw [atJump,BitVec.add_assoc]
    rfl
  · change (runDecoded middle s).pc + 4#64 = _
    rw [atJump,BitVec.add_assoc]
    rfl
  all_goals simp (config := {decide := true}) [second,middle,negJump,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setPC,
    State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write]

#print axioms enter_mul
#print axioms enter_neg
end Crypto.BlsG2MulNegX.ARM64
