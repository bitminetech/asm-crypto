import Proofs.BlsExpandMessageXmd.ARMStable
import Proofs.BlsXmd.ARMStack

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.BlsXmd.ARM64 (Saved)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents restoreState savedRegister)

def report (p : Path) : Instr :=
  if p = .length then .moveWide .W64 .MOVZ .x0 11 0 else .moveWide .W64 .MOVZ .x0 1 0

def reported (p : Path) (s : State) := (s.writeReg64 .x0 p.code).advancePC

def rejectEvents (s : State) (link : Word) : List InstructionObservation :=
  ⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩ :: frameReturnEvents (s.pc+4) s.sp 96 link

theorem report_bytes (p : Path) (fail : p ≠ .expand) :
    checkStraightLine (programAt outer) (destination p) [report p] = true ∧
    checkStraightLine (programAt outer) (destination p+4) (restoreCode 96) = true := by
  cases p <;> first | contradiction | decide +kernel

theorem report_step (p : Path) (fail : p ≠ .expand) (s : State) :
    runDecoded [report p] s = reported p s ∧
    decodedEvents [report p] s = [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩] := by
  cases p <;> first | contradiction | exact ⟨rfl,rfl⟩

variable {entry s t : State} {base : Address} {p : Path}

theorem reject_replay (fail : p ≠ .expand) (saved : Saved entry s)
    (pc : s.pc = addr base (destination p))
    (loaded : (programAt outer base).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (programAt outer base) s (report p :: restoreCode 96)
      (rejectEvents s (entry.readReg64 .lr)) (restoreState (reported p s) 96) := by
  obtain ⟨code,ret⟩ := report_bytes p fail
  obtain ⟨step,evt⟩ := report_step p fail s
  have start := fragment code pc loaded (by rw [step]; exact live)
  rw [step,evt] at start
  have frame : Saved entry (reported p s) := saved.keep rfl rfl
  have next : (reported p s).pc = addr base (destination p+4) := by
    change s.pc+4#64 = _
    rw [pc,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]
  exact start.append (frame.leave ret next loaded live)

structure Returned (entry s out : State) (code : Word) : Prop where
  result : out.readReg64 .x0 = code
  pc : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  frame : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)
  memory : out.mem = s.mem
  live : out.status = s.status

theorem reject_result (p : Path) (saved : Saved entry s) :
    Returned entry s (restoreState (reported p s) 96) p.code := by
  have frame : Saved entry (reported p s) := saved.keep rfl rfl
  obtain ⟨pc,sp,x0,mem,regs⟩ := frame.restored
  exact ⟨x0,pc,sp,regs,mem,rfl⟩

theorem reject_exact (gates : GateRun base s p) (fail : p ≠ .expand) (saved : Saved entry s)
    (loaded : (programAt outer base).CodeLoaded s.mem) :
    ∃ out, Replay (programAt outer base) s (gateCode p ++ report p :: restoreCode 96)
      (gateEvents s p ++ rejectEvents (lastState s p) (entry.readReg64 .lr)) out ∧
      Returned entry s out p.code := by
  have stable := gate_stable s p
  have frame := saved.keep stable.sp stable.mem
  have code := gates.replay.keeps_code (gate_allowed p) loaded
  have last := reject_replay fail frame gates.pc code gates.replay.done_running
  have ret := reject_result p frame
  exact ⟨_,gates.replay.append last,ret.result,ret.pc,ret.stack,ret.frame,
    ret.memory.trans stable.mem,ret.live.trans stable.live⟩

#print axioms report_bytes
#print axioms report_step
#print axioms reject_replay
#print axioms reject_result
#print axioms reject_exact

end Crypto.BlsExpandMessageXmd.ARM64
