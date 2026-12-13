import Proofs.BlsFp2SquareStandard.X86Code
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller entered_caller_state)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def resolve (s : Cpu) : Slot → Val
  | .temporary off => s.regs.get .rsp + BitVec.ofNat 64 off
  | .input off => s.regs.get .rbp + BitVec.ofNat 64 off
  | .result off => s.regs.get .rbx + BitVec.ofNat 64 off

def prepareOffset : Site → Nat
  | .sum => 23 | .difference => 40 | .cross => 58 | .real => 76 | .imaginary => 93

def x86Callee (site : Site) (base : Val) := base + BitVec.ofInt 64 site.op.x86Delta
def x86Resume (site : Site) (base : Val) := base + BitVec.ofNat 64 (site.x86Offset + 5)
abbrev x86Op := call

def x86Entered (site : Site) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (x86Resume site base)
    rip := x86Callee site base}

def actualArgs (site : Site) (s : Cpu) := execute (arguments site) s

def actualEntry (site : Site) (start curr : Cpu) := x86Entered site start.rip (actualArgs site curr)

structure Prepared (site : Site) (s t : Cpu) : Prop where
  output : t.regs.get .rdx = resolve s site.arguments.result
  left : t.regs.get .rdi = resolve s site.arguments.left
  right : t.regs.get .rsi = resolve s site.arguments.right
  sp : t.regs.get .rsp = s.regs.get .rsp
  outSaved : t.regs.get .rbx = s.regs.get .rbx
  inputSaved : t.regs.get .rbp = s.regs.get .rbp
  mem : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.x86Offset - prepareOffset site)
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem prepare (site : Site) (s : Cpu) (live : s.ms = none) : Prepared site s (actualArgs site s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [actualArgs, arguments, Site.arguments, resolve, Site.x86Offset, prepareOffset,
      address, execute, lea_reg, Regs.get_set_ne, Regs.get_set_same, live, BitVec.add_assoc]

theorem call_effect (site : Site) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.x86Offset)
    (valid : canonical (x86Callee site base) = true) :
    step (x86Op site) s = x86Entered site base s := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (site.op.x86Delta - site.x86Offset - 5) =
      x86Callee site base := by
    cases site <;> rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have back : s.rip + 5#64 = x86Resume site base := by
    rw [pc, x86Resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical (s.rip + 5#64 + BitVec.ofInt 64 (site.op.x86Delta - site.x86Offset - 5)) = true :=
    target ▸ valid
  rw [x86Op, call, step_call_rel _ live canonicalTarget, x86Entered, target, back]
  rfl

end Crypto.BlsFp2SquareStandard.X86_64
