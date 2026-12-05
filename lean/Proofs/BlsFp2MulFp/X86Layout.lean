import Proofs.BlsFp2MulFp.X86Invocation
import Proofs.BlsFp2MulFp.ARMWindows

namespace Crypto.BlsFp2MulFp.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.BlsFp2MulFp.ARM64 (Window Destination Left Right)
open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, slice (stackRegion s) 0 64⟩

def captured (s : Cpu) := execute capture s

structure Pointers (start curr : Cpu) : Prop where
  output : curr.regs.get .rbx = (layout start).output
  input : curr.regs.get .rbp = (layout start).input
  scalar : curr.regs.get .r12 = (layout start).scalar
  stack : curr.regs.get .rsp = start.regs.get .rsp - 56#64

theorem Pointers.destination {s curr : Cpu} (p : Pointers s curr) (site : Site) :
    curr.regs.get .rbx + BitVec.ofNat 64 site.offset = (Destination site).base (layout s) := by
  rw [p.output]
  cases site <;> rfl

theorem Pointers.left {s curr : Cpu} (p : Pointers s curr) (site : Site) :
    curr.regs.get .rbp + BitVec.ofNat 64 site.offset = (Left site).base (layout s) := by
  rw [p.input]
  cases site <;> rfl

theorem stack_offset (s : Cpu) : s.regs.get .rsp - 56#64 = (stackRegion s).base + 64#64 := by
  change s.regs.get .rsp - 56#64 = s.regs.get .rsp - 120#64 + 64#64
  bv_omega

theorem spill_inside {base : Val} (c : Invocation base) (p : Val) :
    (layout c.cpu).spill.Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 0 64 c.stackValid (by change _ ≤ 120; decide) (by decide) p

theorem layout_valid {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.outputValid, c.inputValid, c.scalarValid, c.aliases, c.outputScalar, ?_, ?_, ?_⟩
  · intro p ⟨spill, output⟩; exact c.stackOutput p ⟨spill_inside c p spill, output⟩
  · intro p ⟨spill, input⟩; exact c.stackInput p ⟨spill_inside c p spill, input⟩
  · intro p ⟨spill, scalar⟩; exact c.stackScalar p ⟨spill_inside c p spill, scalar⟩

private theorem mov_eq (d r : GPR) : mov d r = Crypto.Poly1305.X86_64.move d r := rfl

def afterCapture (s : Cpu) : Cpu :=
  let q := enteredCaller s 8#64 4
  {q with regs := ((q.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)
          rip := s.rip + 23#64}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) : captured s = afterCapture s := by
  let q := enteredCaller s 8#64 4
  obtain ⟨status, pc, regs, mem⟩ := entered_caller_state s 8#64 4
  have wake : q.ms = none := status.trans live
  rw [captured, capture, Crypto.Poly1305.X86_64.execute_append, caller_enter_execution s _ _ live]
  simp (config := {decide := true}) [mov_eq, execute, Crypto.Poly1305.X86_64.move_effect,
    wake, status, live, afterCapture, pc, regs, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem pointers_captured (s : Cpu) (live : s.ms = none) : Pointers s (captured s) := by
  rw [capture_effect s live]
  obtain ⟨_, _, regs, _⟩ := entered_caller_state s 8#64 4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [afterCapture, layout, regs, Regs.get_set_same, Regs.get_set_ne,
      callerStack, BitVec.sub_sub]

structure WordsPlaced {base : Val} (c : Invocation base) (site : Site) (entry : Cpu) : Prop where
  left : entry.regs.get .rsi = (Left site).base (layout c.cpu)
  right : entry.regs.get .rdx = (Right site).base (layout c.cpu)
  output : entry.regs.get .rdi = (Destination site).base (layout c.cpu)

end Crypto.BlsFp2MulFp.X86_64
