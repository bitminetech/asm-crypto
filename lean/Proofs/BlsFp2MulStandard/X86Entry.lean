import Proofs.BlsFp2MulStandard.X86Code
import Proofs.BlsFp2Neg.X86Entry
import Proofs.BlsFp2MulStandard.Storage

namespace Crypto.BlsFp2MulStandard.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.BlsFp2Mul (Layout)

def resolve (s : Cpu) : Slot → Val
  | .temporary off => s.regs.get .rsp + BitVec.ofNat 64 off
  | .left off => s.regs.get .rbp + BitVec.ofNat 64 off
  | .right off => s.regs.get .r12 + BitVec.ofNat 64 off
  | .result off => s.regs.get .rbx + BitVec.ofNat 64 off

def prepareOffset : Site → Nat
  | .leftSum => 26 | .rightSum => 43 | .cross => 62 | .low => 81
  | .high => 98 | .crossMinusLow => 117 | .imaginary => 139 | .real => 161

def callee (sha : Bool) (site : Site) (base : Val) := base + BitVec.ofInt 64 (site.op.x86Delta sha)
def resume (site : Site) (base : Val) := base + BitVec.ofNat 64 (site.x86Offset + 5)

def entered (sha : Bool) (site : Site) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume site base)
    rip := callee sha site base}

def prepared (site : Site) (s : Cpu) := execute (arguments site) s

structure Prepared (site : Site) (s t : Cpu) : Prop where
  result : t.regs.get .rdx = resolve s site.arguments.result
  left : t.regs.get .rdi = resolve s site.arguments.left
  right : t.regs.get .rsi = resolve s site.arguments.right
  sp : t.regs.get .rsp = s.regs.get .rsp
  resultSaved : t.regs.get .rbx = s.regs.get .rbx
  leftSaved : t.regs.get .rbp = s.regs.get .rbp
  rightSaved : t.regs.get .r12 = s.regs.get .r12
  mem : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (site.x86Offset - prepareOffset site)
  live : t.ms = none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem prepare (site : Site) (s : Cpu) (live : s.ms = none) : Prepared site s (prepared site s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [prepared, arguments, Site.arguments, resolve, Site.x86Offset, prepareOffset,
      address, execute, lea_reg, Regs.get_set_ne, Regs.get_set_same, live, BitVec.add_assoc]

theorem enter (sha : Bool) (site : Site) (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.x86Offset)
    (valid : canonical (callee sha site base) = true) :
    step (call sha site) s = entered sha site base s := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (site.op.x86Delta sha - site.x86Offset - 5) =
      callee sha site base := by
    cases sha <;> cases site <;> rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have back : s.rip + 5#64 = resume site base := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical (s.rip + 5#64 + BitVec.ofInt 64 (site.op.x86Delta sha - site.x86Offset - 5)) = true :=
    target ▸ valid
  rw [call, step_call_rel _ live canonicalTarget, entered, target, back]
  rfl

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdx, s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rsp - 248#64⟩

def captured (s : Cpu) : Cpu := execute capture s

structure Pointers (start curr : Cpu) : Prop where
  result : curr.regs.get .rbx = (layout start).destination
  left : curr.regs.get .rbp = (layout start).left
  right : curr.regs.get .r12 = (layout start).right
  scratch : curr.regs.get .rsp = (layout start).work

theorem Pointers.resolve {s curr : Cpu} (ptrs : Pointers s curr) (slot : Slot) :
    X86_64.resolve curr slot = Crypto.BlsFp2MulStandard.address (layout s) slot := by
  cases slot <;> simp only [X86_64.resolve, Crypto.BlsFp2MulStandard.address,
    ptrs.left, ptrs.right, ptrs.scratch, ptrs.result]

private theorem move_eq (d r : GPR) : mov d r = Crypto.Poly1305.X86_64.move d r := rfl

def afterCapture (s : Cpu) : Cpu :=
  let q := enteredCaller s 200#64 7
  {q with regs := ((q.regs.set .rbp (s.regs.get .rdi)).set .r12 (s.regs.get .rsi)).set .rbx (s.regs.get .rdx)
          rip := s.rip + 26#64}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) : captured s = afterCapture s := by
  let q := enteredCaller s 200#64 7
  obtain ⟨status, pc, regs, _⟩ := entered_caller_state s 200#64 7
  have wake : q.ms = none := status.trans live
  rw [captured, capture, Crypto.Poly1305.X86_64.execute_append, caller_enter_execution s _ _ live]
  simp (config := {decide := true}) [move_eq, execute, Crypto.Poly1305.X86_64.move_effect,
    wake, status, live, afterCapture, pc, regs, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem pointers_captured (s : Cpu) (live : s.ms = none) : Pointers s (captured s) := by
  rw [capture_effect s live]
  obtain ⟨_, _, regs, _⟩ := entered_caller_state s 200#64 7
  constructor <;> simp (config := {decide := true}) [afterCapture, layout, regs, Regs.get_set_same,
    Regs.get_set_ne, callerStack, BitVec.sub_sub]

theorem prepared_pointers {start curr : Cpu} (p : Pointers start curr) (site : Site) (live : curr.ms = none) :
    Pointers start (prepared site curr) := by
  have h := prepare site curr live
  exact ⟨h.resultSaved.trans p.result, h.leftSaved.trans p.left, h.rightSaved.trans p.right, h.sp.trans p.scratch⟩

theorem prepared_arguments {start curr : Cpu} (p : Pointers start curr) (site : Site) (live : curr.ms = none) :
    let entry := prepared site curr
    entry.regs.get .rdx = Crypto.BlsFp2MulStandard.address (layout start) site.arguments.result ∧
    entry.regs.get .rdi = Crypto.BlsFp2MulStandard.address (layout start) site.arguments.left ∧
    entry.regs.get .rsi = Crypto.BlsFp2MulStandard.address (layout start) site.arguments.right := by
  have h := prepare site curr live
  exact ⟨h.result.trans (p.resolve _), h.left.trans (p.resolve _), h.right.trans (p.resolve _)⟩

end Crypto.BlsFp2MulStandard.X86_64
