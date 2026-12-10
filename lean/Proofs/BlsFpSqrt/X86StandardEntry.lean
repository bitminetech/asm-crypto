import Models.BlsFpSqrtStandardImage
import Models.BlsFpSqrtStandardADXImage
import Proofs.BlsFpSqrt.X86Code
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.BlsFpSqrt.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64
  (execute_append callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state leaWord lea_word_effect move move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

private def regionFrom (instructions : List (Array UInt8)) (first last : Nat) : List (Array UInt8) :=
  let indexed := instructions.foldl (fun (pc, code) instruction =>
    (pc + instruction.size, code ++ [(pc, instruction)])) (0, [])
  (indexed.2.filter fun (pc, _) => first ≤ pc && pc < last).map Prod.snd

def loadExponent : Instr := ⟨.lea .q .rsi (relative 70074#64), 7⟩
def arguments : List Instr := [move .rbx .rsi, move .rbp .rdi, move .rdi .rdi,
  loadExponent, leaWord .rdx .rsp 0 4]
def entry : List Instr := callerEnter 104#64 4 ++ arguments

theorem entry_checked : (regionFrom Crypto.BlsFpSqrt.Standard.x86Instructions 0 34).mapM Crypto.BlsFpSqrt.X86_64.decodeChunk = some entry := by
  decide +kernel

theorem entry_adx_checked :
    (regionFrom Crypto.BlsFpSqrt.Standard.x86ADXInstructions 0 34).mapM
      Crypto.BlsFpSqrt.X86_64.decodeChunk = some entry := by decide +kernel

def squareArguments : List Instr := [leaWord .rdi .rsp 0 4, leaWord .rsi .rsp 0 4,
  leaWord .rdx .rsp 48 5]

theorem square_checked :
    (regionFrom Crypto.BlsFpSqrt.Standard.x86Instructions 39 52).mapM
      Crypto.BlsFpSqrt.X86_64.decodeChunk = some squareArguments := by decide +kernel

theorem square_adx_checked :
    (regionFrom Crypto.BlsFpSqrt.Standard.x86ADXInstructions 39 52).mapM
      Crypto.BlsFpSqrt.X86_64.decodeChunk = some squareArguments := by decide +kernel

structure SquarePrepared (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 13#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  first : out.regs.get .rdi = s.regs.get .rsp
  second : out.regs.get .rsi = s.regs.get .rsp
  result : out.regs.get .rdx = s.regs.get .rsp + 48#64
  memory : out.mem = s.mem

theorem square_prepare (s : Cpu) (live : s.ms = none) :
    SquarePrepared s (execute squareArguments s) := by
  simp only [squareArguments, execute, List.foldl_cons, List.foldl_nil]
  simp only [lea_word_effect, live]
  constructor <;> simp (config := {decide := true}) [live, Regs.get_set_ne, BitVec.add_assoc]

def entered (s : Cpu) : Cpu := execute entry s

structure Prepared (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 34#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 152#64
  memory : out.mem = pushedMemory s 6
  input : out.regs.get .rdi = s.regs.get .rdi
  power : out.regs.get .rsi = s.rip + 70104#64
  candidate : out.regs.get .rdx = s.regs.get .rsp - 152#64
  savedOutput : out.regs.get .rbx = s.regs.get .rsi
  savedInput : out.regs.get .rbp = s.regs.get .rdi

private theorem exponent_effect (s : Cpu) (live : s.ms = none) :
    step loadExponent s = { s with
      regs := s.regs.set .rsi (s.rip + 7#64 + 70074#64)
      rip := s.rip + 7#64 } := by
  unfold loadExponent
  rw [step_lea _ _ _ live rfl]
  simp [Value.writeView_q, relative, Ea.offset, BitVec.add_comm]

theorem prepare (s : Cpu) (live : s.ms = none) : Prepared s (entered s) := by
  let start := enteredCaller s 104#64 4
  obtain ⟨running, pc, regs, memory⟩ := entered_caller_state s 104#64 4
  change start.ms = s.ms at running
  change start.rip = s.rip + (10#64 + 4#64) at pc
  change start.regs = s.regs.set .rsp (callerStack s 104#64) at regs
  change start.mem = pushedMemory s 6 at memory
  have alive : start.ms = none := running.trans live
  unfold entered entry
  rw [execute_append, caller_enter_execution _ _ _ live]
  change Prepared s (execute arguments start)
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  simp only [move_effect, exponent_effect, lea_word_effect, alive]
  constructor <;>
    simp (config := {decide := true}) [alive, pc, regs, memory, Regs.get_set_ne,
      callerStack, BitVec.sub_sub, BitVec.add_assoc]

end Crypto.BlsFpSqrt.X86_64.Standard
