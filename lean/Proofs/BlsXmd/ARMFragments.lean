import Proofs.BlsXmd.ARMCopy
import Proofs.Poly1305.ARM64Replay
import Proofs.HMACSHA256.ARM64Ranges

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay
  routineImage localInstruction)

theorem replay_events {p : Arm64.Program} {s out : State} {code : List Instr}
    {events : List InstructionObservation} (path : Replay p s code events out) :
    events = decodedEvents code s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents,ih];rfl

theorem fragment {r : Routine} {base : Address} {s : State} {off : Nat} {code : List Instr}
    (checked : checkStraightLine (programAt r) off code = true)
    (pc : s.pc = addr base off) (loaded : (programAt r base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) :
    Replay (programAt r base) s code (decodedEvents code s) (runDecoded code s) := by
  have same : routineImage [r.image] = programAt r := by
    funext a
    simp [routineImage,programAt]
  rw [← same] at checked loaded ⊢
  obtain ⟨events,path⟩ := fragment_replay checked pc loaded done
  rwa [← replay_events path]

inductive CopySite where
  | oversize | short | message | seed | block | output
  deriving DecidableEq

def CopySite.offset : CopySite → Nat
  | .oversize => 104
  | .short => 172
  | .message => 240
  | .seed => 284
  | .block => 384
  | .output => 464

def CopySite.tag : CopySite → Bool
  | .oversize | .short => true
  | _ => false

theorem copy_sites (image : Image) (site : CopySite) :
    checkStraightLine (programAt (routine image)) site.offset [skip] = true ∧
    checkStraightLine (programAt (routine image)) (site.offset + 4) (cycle site.tag) = true := by
  cases image <;> cases site <;> decide +kernel

theorem cycle_local (dst : Bool) : (cycle dst).all localInstruction = true := by
  cases dst <;> decide +kernel

theorem guard_event (s : State) :
    decodedEvents [skip] s = [⟨s.pc,(guardState s).pc,s.sp,s.sp,[]⟩] := by
  simp only [decodedEvents,instructionObservation,guard_step]
  rfl

def byteEvents (pc sp src dst : Address) (last : Bool) : List InstructionObservation :=
  [⟨pc,pc+4,sp,sp,[⟨false,src,1⟩]⟩,
   ⟨pc+4,pc+8,sp,sp,[⟨true,dst,1⟩]⟩,
   ⟨pc+8,pc+12,sp,sp,[]⟩,
   ⟨pc+12,pc+(if last then 16 else 0),sp,sp,[]⟩]

local notation "execute" => Arm64.execInstWithSvc Arm64.noSyscalls

theorem cycle_events (dst : Bool) (s : State) (ready : Ready dst s) :
    decodedEvents (cycle dst) s = byteEvents s.pc s.sp (s.readReg64 (source dst))
      (s.readReg64 .x10) (s.readReg64 .x12 == 1#64) := by
  let a := execute (readByte dst) s
  let b := execute storeByte a
  let c := execute decrease b
  have load : a = afterRead dst s := load_step _ _ ready.read
  have store : b = afterStore a := store_step _ (by rw [load]; cases dst <;> exact ready.write)
  have pcA : a.pc = s.pc + 4#64 := load ▸ rfl
  have pcB : b.pc = s.pc + 8#64 := by
    rw [store]
    change a.pc + 4#64 = _
    rw [pcA,BitVec.add_assoc]
    rfl
  have pcC : c.pc = s.pc + 12#64 := by
    change b.pc + 4#64 = _
    rw [pcB,BitVec.add_assoc]
    rfl
  have spA : a.sp = s.sp := by rw [load];cases dst <;> rfl
  have spB : b.sp = s.sp := store ▸ spA
  have spC : c.sp = s.sp := spB
  have dest : a.readReg64 .x10 = s.readReg64 .x10 := by rw [load];cases dst <;> rfl
  have fin : execute again c = advance dst s := cycle_step dst s ready
  change ([⟨s.pc,a.pc,s.sp,a.sp,dataAccesses (readByte dst) s⟩,
    ⟨a.pc,b.pc,a.sp,b.sp,dataAccesses storeByte a⟩,
    ⟨b.pc,c.pc,b.sp,c.sp,[]⟩,
    ⟨c.pc,(execute again c).pc,c.sp,(execute again c).sp,[]⟩] : List InstructionObservation) = _
  rw [fin,(cycle_effect dst s).pc,(cycle_effect dst s).stack]
  simp [byteEvents,readByte,storeByte,dataAccesses,Arm64.evalAddrMode,pcA,pcB,pcC,
    spA,spB,spC,dest]

#print axioms replay_events
#print axioms fragment
#print axioms copy_sites
#print axioms cycle_local
#print axioms guard_event
#print axioms cycle_events

end Crypto.BlsXmd.ARM64
