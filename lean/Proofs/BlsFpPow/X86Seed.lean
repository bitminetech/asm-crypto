import Proofs.BlsFpPow.X86Calls
import Proofs.X25519Invert.X86Copy
import Proofs.Poly1305.X86CallerFrame
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode)
open Crypto.X25519.Invert.X86_64 (copyPrefix CopyResult copy_prefix)
open Crypto.Poly1305.X86_64 (callerStack callerEnter enteredCaller entered_caller_state
  caller_enter_execution move move_effect leaWord execute_append)

def localStack (s : Cpu) : Val := callerStack s 824#64

def capture : List Instr := callerEnter 824#64 7 ++ [move .rbx .rdi, move .rbp .rdx]

def captureState (s : Cpu) : Cpu :=
  execute [move .rbx .rdi, move .rbp .rdx] (enteredCaller s 824#64 7)

def oneAddress (base : Val) : Val := base + BitVec.ofNat 64 x86OneDelta

def onePointers (off size : Nat) : List Instr :=
  [⟨.lea .q .rcx (relative (BitVec.ofNat 64 (x86OneDelta - (off + 7)))), 7⟩,
   leaWord .rdx .rsp (BitVec.ofNat 64 size) (if size = 0 then 4 else 5)]

def inputPointers : List Instr := [leaWord .rcx .rsi 0#64 3, leaWord .rdx .rsp 96#64 5]

def staticCopy : List Instr :=
  copyPrefix .rcx .rdx 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 3 else 4) 6

def checkSpan (start : Nat) : List Instr → Bool
  | [] => true
  | i :: tail => decide (decodeAt decodeChunk x86Instructions start = some i) && checkSpan (start + i.len) tail

set_option maxRecDepth 18000 in
theorem seed_sites :
    checkSpan 0 capture = true ∧ checkSpan 23 (onePointers 23 48) = true ∧
    checkSpan 35 staticCopy = true ∧ checkSpan 81 inputPointers = true ∧ checkSpan 257 (onePointers 257 0) = true ∧
    checkSpan 268 staticCopy = true ∧ checkSpan 640 (returnCode 824#64 7) = true := by
  decide +kernel

structure Captured (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = localStack s
  destination : t.regs.get .rbx = s.regs.get .rdi
  exponent : t.regs.get .rbp = s.regs.get .rdx
  source : t.regs.get .rsi = s.regs.get .rsi
  pc : t.rip = s.rip + 23#64
  memory : t.mem = pushedMemory s 6
  active : t.ms = none

set_option maxRecDepth 16000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) :
    execute capture s = captureState s ∧ Captured s (captureState s) := by
  constructor
  · rw [capture, execute_append, caller_enter_execution _ _ _ live]
    rfl
  · let entered := enteredCaller s 824#64 7
    let dst := step (move .rbx .rdi) entered
    obtain ⟨active, pc, regs, mem⟩ := entered_caller_state s 824#64 7
    change entered.ms = s.ms at active
    change entered.regs = _ at regs
    change entered.rip = _ at pc
    change entered.mem = _ at mem
    have first := move_effect entered .rbx .rdi (active.trans live)
    have dstLive : dst.ms = none := (congrArg Cpu.ms first).trans (active.trans live)
    have second := move_effect dst .rbp .rdx dstLive
    change Captured s (step (move .rbp .rdx) dst)
    rw [second]
    constructor <;> simp (config := {decide := true}) [dst, first, regs, pc, mem, localStack,
      active, live, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.BlsFpPow.X86_64
