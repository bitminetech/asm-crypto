import Proofs.BlsFp2Inverse.X86Code
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsFp2Inverse.X86_64

open X86

variable {fast : Bool}
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller entered_caller_state callerStack)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFp2Neg.X86_64 (lea_reg move_effect)

def resolved (s : Cpu) : Slot → Val
  | .temporary n => s.regs.get .rsp + BitVec.ofNat 64 n
  | .input n => s.regs.get .rbp + BitVec.ofNat 64 n
  | .output n => s.regs.get .rbx + BitVec.ofNat 64 n

def setupOffset : Site → Nat
  | .squareReal => 20 | .squareImag => 37 | .norm => 55 | .invertNorm => 72
  | .real => 83 | .imagMagnitude => 99 | .imag => 117

def target (fast : Bool) (site : Site) (base : Val) := base + BitVec.ofInt 64 (if fast then site.operation.x86ShaDelta else site.operation.x86Delta)
def resume (site : Site) (base : Val) := base + BitVec.ofNat 64 (site.x86Offset + 5)

def entered (fast : Bool) (site : Site) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume site base)
    rip := target fast site base}

def actualArgs (site : Site) (s : Cpu) := execute (arguments site) s

structure Prepared (site : Site) (s t : Cpu) : Prop where
  registers : ((List.zip [GPR.rdi, .rsi, .rdx] site.arguments).all fun (reg, slot) =>
    t.regs.get reg == resolved s slot) = true
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.x86Offset - setupOffset site)
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem arguments_effect (site : Site) (s : Cpu) (live : s.ms = none) : Prepared site s (actualArgs site s) := by
  have move := move_effect
  change ∀ s dst src, s.ms = none → step (Crypto.BlsFpMul.X86_64.mov dst src) s =
    {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} at move
  cases site <;> constructor <;>
    simp (config := {decide := true}) [actualArgs, arguments, Site.arguments, resolved, Site.x86Offset, setupOffset,
      address, execute, lea_reg, move, Regs.get_set_ne, Regs.get_set_same, live, BitVec.add_assoc]

theorem call_effect (fast : Bool) (site : Site) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.x86Offset) (valid : canonical (target fast site base) = true) :
    step (callFor fast site) s = entered fast site base s := by
  have dest : s.rip + 5#64 + BitVec.ofInt 64 ((if fast then site.operation.x86ShaDelta else site.operation.x86Delta) - site.x86Offset - 5) =
      target fast site base := by
    cases fast <;> cases site <;> rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have back : s.rip + 5#64 = resume site base := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalDest : canonical (s.rip + 5#64 + BitVec.ofInt 64
      ((if fast then site.operation.x86ShaDelta else site.operation.x86Delta) - site.x86Offset - 5)) = true := dest ▸ valid
  rw [callFor, step_call_rel _ live canonicalDest, entered, dest, back]
  rfl

structure Captured (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = s.rip + 20#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 152#64
  memory : t.mem = pushedMemory s 6
  output : t.regs.get .rbx = s.regs.get .rsi
  input : t.regs.get .rbp = s.regs.get .rdi

theorem enter_effect (s : Cpu) (live : s.ms = none) : Captured s (execute enter s) := by
  let saved := enteredCaller s 104#64 4
  obtain ⟨running, pc, regs, memory⟩ := entered_caller_state s 104#64 4
  change saved.ms = s.ms at running
  change saved.rip = s.rip + (10#64 + 4#64) at pc
  change saved.regs = s.regs.set .rsp (callerStack s 104#64) at regs
  change saved.mem = pushedMemory s 6 at memory
  have alive := running.trans live
  unfold enter
  rw [Crypto.Poly1305.X86_64.execute_append, caller_enter_execution _ _ _ live]
  change Captured s (execute [Crypto.BlsFp2Neg.X86_64.move .rbx .rsi,
    Crypto.BlsFp2Neg.X86_64.move .rbp .rdi] saved)
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ alive, move_effect _ _ _ (by exact alive)]
  constructor <;>
    simp (config := {decide := true}) [alive, pc, regs, memory, Regs.get_set_ne,
      callerStack, BitVec.sub_sub, BitVec.add_assoc]

end Crypto.BlsFp2Inverse.X86_64
