import Proofs.BlsFpSqrt.X86Code
import Models.BlsFpInverseStandardImage
import Reference.BlsFpInverse
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.BlsFpInverse.Standard
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64
  (execute_append callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def exponentAt (base : Val) : Val := base + BitVec.ofNat 64 x86ExponentDelta
def powDelta (fast : Bool) : Int := if fast then x86ADXPowDelta else x86PowDelta
def powAt (fast : Bool) (base : Val) : Val := base + BitVec.ofInt 64 (powDelta fast)
def instructions (fast : Bool) : List (Array UInt8) := if fast then x86ADXInstructions else x86Instructions

def loadExponent : Instr := ⟨.lea .q .rsi (relative (BitVec.ofNat 64 (x86ExponentDelta - 24))), 7⟩
def nop : Instr := ⟨.nop none, 1⟩
def arguments : List Instr := [move .rdx .rsi, loadExponent, nop, nop, nop, nop, nop, nop]
def entry : List Instr := callerEnter 8#64 4 ++ arguments

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x90] then some nop else Crypto.BlsFpSqrt.X86_64.decodeChunk bytes

def entered (s : Cpu) : Cpu := execute entry s

structure Prepared (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 30#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  memory : out.mem = pushedMemory s 6
  output : out.regs.get .rdx = s.regs.get .rsi
  input : out.regs.get .rdi = s.regs.get .rdi
  exponent : out.regs.get .rsi = exponentAt s.rip

private theorem exponent_effect (s : Cpu) (live : s.ms = none) :
    step loadExponent s = {s with
      regs := s.regs.set .rsi (s.rip + 7#64 + BitVec.ofNat 64 (x86ExponentDelta - 24))
      rip := s.rip + 7#64} := by
  unfold loadExponent
  rw [step_lea _ _ _ live rfl]
  simp [Value.writeView_q, relative, Ea.offset, BitVec.add_comm]

theorem nop_effect (s : Cpu) (live : s.ms = none) :
    step nop s = {s with rip := s.rip + 1#64} :=
  step_nop none live rfl

set_option maxHeartbeats 2000000 in
theorem prepare (s : Cpu) (live : s.ms = none) : Prepared s (entered s) := by
  let start := enteredCaller s 8#64 4
  obtain ⟨running, pc, regs, memory⟩ := entered_caller_state s 8#64 4
  change start.ms = s.ms at running
  change start.rip = s.rip + (10#64 + 4#64) at pc
  change start.regs = s.regs.set .rsp (callerStack s 8#64) at regs
  change start.mem = pushedMemory s 6 at memory
  have alive : start.ms = none := running.trans live
  unfold entered entry
  rw [execute_append, caller_enter_execution _ _ _ live]
  change Prepared s (execute arguments start)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdx .rsi alive, exponent_effect _ (by exact alive)]
  simp (disch := exact alive) only [nop_effect]
  constructor <;>
    simp (config := {decide := true}) [alive, pc, regs, memory, Regs.get_set_ne,
      callerStack, BitVec.sub_sub, exponentAt, x86ExponentDelta, BitVec.add_assoc]

end Crypto.BlsFpInverse.X86_64.Standard
