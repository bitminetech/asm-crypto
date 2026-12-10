import Proofs.BlsG1InSubgroup.X86Result
import Proofs.Poly1305.X86CallerFrame

set_option maxRecDepth 16000

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution caller_leave_execution enteredCaller entered_caller_state move move_effect execute_append)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode)

def captureCode : List Instr :=
  callerEnter 344#64 7 ++ [move .rbx .rdi,move .rbp .rsi]

def releaseCode : List Instr := returnCode 344#64 7

theorem capture_decode (adx : Bool) :
    [0,1,2,4,6,8,10,17,20].map (wrapperAt adx) = captureCode.map some := by
  cases adx <;> decide +kernel

theorem release_decode (adx : Bool) :
    [634,641,643,645,647,649,650,651].map (wrapperAt adx) = releaseCode.map some := by
  cases adx <;> decide +kernel

structure Captured (s t : Cpu) : Prop where
  point : t.regs.get .rbx = s.regs.get .rdi
  destination : t.regs.get .rbp = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp-392#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip+23#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute captureCode s) := by
  rw [captureCode,execute_append,caller_enter_execution _ _ _ live]
  let head := enteredCaller s 344#64 7
  obtain ⟨running,pc,regs,mem⟩ := entered_caller_state s 344#64 7
  have ready : head.ms = none := running.trans live
  change Captured s (step (move .rbp .rsi) (step (move .rbx .rdi) head))
  have first := move_effect head .rbx .rdi ready
  have nextLive : (step (move .rbx .rdi) head).ms = none := (congrArg Cpu.ms first).trans ready
  rw [move_effect (step (move .rbx .rdi) head) .rbp .rsi nextLive,first]
  have registers : head.regs = s.regs.set .rsp (Crypto.Poly1305.X86_64.callerStack s 344#64) := regs
  have memory : head.mem = pushedMemory s 6 := mem
  have position : head.rip = s.rip+17#64 := pc
  constructor <;>
    simp (config := {decide := true}) [registers,memory,position,ready,Regs.get_set_same,Regs.get_set_ne,
      BitVec.add_assoc,Crypto.Poly1305.X86_64.callerStack]
  bv_omega

theorem release_effect (s : Cpu) (live : s.ms = none)
    (canonicalReturn : canonical (s.mem.readSize .q (s.regs.get .rsp + 392#64)) = true) :
    execute releaseCode s = Crypto.HMACSHA256.X86_64.restoredState s 344#64 7 := by
  apply caller_leave_execution s 344#64 7 live
  rw [BitVec.add_assoc]
  exact canonicalReturn

#print axioms release_effect
#print axioms capture_decode
#print axioms release_decode
#print axioms capture_effect

end Crypto.BlsG1InSubgroup.X86_64
