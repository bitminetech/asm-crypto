import Proofs.BlsFp2Mul.CallSites
import Proofs.BlsFp2Mul.X86Code
import Proofs.BlsFp2MulNr.X86Entry

namespace Crypto.BlsFp2Mul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution)
open Crypto.BlsFpMul.X86_64 (mov)
theorem execute_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def operationArgs : CallSite → List Instr
  | .firstProduct => firstMulArgs
  | .secondProduct => secondMulArgs
  | .leftSum => leftAddArgs
  | .rightSum => rightAddArgs
  | .crossProduct => crossMulArgs
  | .removeFirst => crossSub0Args
  | .removeSecond => crossSub1Args
  | .realDifference => realSubArgs

def resolved (s : Cpu) : Address → Val
  | .result off => s.regs.get .rbx + BitVec.ofNat 64 off
  | .inputA off => s.regs.get .rbp + BitVec.ofNat 64 off
  | .inputB off => s.regs.get .r12 + BitVec.ofNat 64 off
  | .scratch off => s.regs.get .rsp + BitVec.ofNat 64 off

def captured (s : Cpu) : Cpu :=
  let q := enteredCaller s 200#64 7
  { q with regs := ((q.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)
           rip := s.rip + 26#64 }

private theorem mov_eq (d r : GPR) : mov d r = Crypto.Poly1305.X86_64.move d r := rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5500000 in
theorem capture (s : Cpu) (live : s.ms = none) :
    execute savePointers s = captured s := by
  let q := enteredCaller s 200#64 7
  obtain ⟨status, pc, regs, mem⟩ := entered_caller_state s 200#64 7
  have wake : q.ms = none := status.trans live
  rw [savePointers, execute_append, caller_enter_execution s _ _ live]
  simp (config := {decide := true}) [mov_eq, execute, Crypto.Poly1305.X86_64.move_effect,
    wake, status, live, captured, pc, regs, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

structure Prepared (site : CallSite) (s t : Cpu) : Prop where
  destination : t.regs.get .rdi = resolved s site.arguments.destination
  left : t.regs.get .rsi = resolved s site.arguments.left
  right : t.regs.get .rdx = resolved s site.arguments.right
  stack : t.regs.get .rsp = s.regs.get .rsp
  resultPointer : t.regs.get .rbx = s.regs.get .rbx
  leftPointer : t.regs.get .rbp = s.regs.get .rbp
  rightPointer : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem arguments_ready (site : CallSite) (s : Cpu) (live : s.ms = none) :
    Prepared site s (execute (operationArgs site) s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [operationArgs, firstMulArgs, secondMulArgs, leftAddArgs,
      rightAddArgs, crossMulArgs, crossSub0Args, crossSub1Args, realSubArgs, address,
      resolved, CallSite.arguments, execute, lea_reg, Regs.get_set_ne, Regs.get_set_same, live]

def x86Op (site : CallSite) : Instr := call site.operation.x86Delta site.x86Offset

def x86Callee (site : CallSite) (base : Val) : Val := base + BitVec.ofInt 64 site.operation.x86Delta

def x86Resume (site : CallSite) (base : Val) : Val := base + BitVec.ofNat 64 (site.x86Offset + 5)

def x86Entered (site : CallSite) (base : Val) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
           mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) ((x86Resume site base))
           rip := (x86Callee site base) }

set_option maxRecDepth 12000 in
theorem call_effect (site : CallSite) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.x86Offset)
    (valid : canonical ((x86Callee site base)) = true) :
    step (x86Op site) s = (x86Entered site base s) := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (site.operation.x86Delta - site.x86Offset - 5) =
      (x86Callee site base) := by
    cases site <;> rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have back : s.rip + 5#64 = (x86Resume site base) := by
    rw [pc, x86Resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical (s.rip + 5#64 + BitVec.ofInt 64 (site.operation.x86Delta - site.x86Offset - 5)) = true :=
    target ▸ valid
  rw [x86Op, call, step_call_rel _ live canonicalTarget, x86Entered, target, back]
  rfl

end Crypto.BlsFp2Mul.X86_64
