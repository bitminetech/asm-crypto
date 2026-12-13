import Proofs.BlsFp2SquareStandard.X86Invocation
import Proofs.BlsFp2SquareStandard.ARMWindows

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution callerStack)
open Crypto.BlsFpMul.X86_64 (mov)
open Crypto.BlsFp2SquareStandard.ARM64 (Window Destination Left Right actual_windows)
open Crypto.BlsFp2Mul (fieldRegion temporaryRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rsi, s.regs.get .rdi, s.regs.get .rsp - 248#64, slice (stackRegion s) 0 64⟩

def captured (s : Cpu) := execute capture s

structure Pointers (start curr : Cpu) : Prop where
  output : curr.regs.get .rbx = (layout start).output
  input : curr.regs.get .rbp = (layout start).input
  scratch : curr.regs.get .rsp = (layout start).scratch

theorem Pointers.resolve {s curr : Cpu} (ptrs : Pointers s curr) (slot : Slot) :
    X86_64.resolve curr slot = (layout s).resolve slot := by
  cases slot
  · simp only [X86_64.resolve, Layout.resolve, ptrs.input]
  · simp only [X86_64.resolve, Layout.resolve, ptrs.scratch]
  · simp only [X86_64.resolve, Layout.resolve, ptrs.output]

theorem scratch_offset (s : Cpu) : (layout s).scratch = (stackRegion s).base + 64#64 := by
  change s.regs.get .rsp - 248#64 = s.regs.get .rsp - 312#64 + 64#64
  bv_omega

theorem scratch_region (s : Cpu) : temporaryRegion (layout s).scratch = slice (stackRegion s) 64 192 := by
  rw [temporaryRegion, scratch_offset]
  rfl

theorem scratch_inside {sha : Bool} {base : Val} (c : Invocation sha base) (p : Val) :
    (temporaryRegion (layout c.cpu).scratch).Contains p → (stackRegion c.cpu).Contains p := by
  rw [scratch_region]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 312; decide) (by decide) p

theorem spill_inside {sha : Bool} {base : Val} (c : Invocation sha base) (p : Val) :
    (layout c.cpu).leafSpill.Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 0 64 c.stackValid (by change _ ≤ 312; decide) (by decide) p

theorem layout_valid {sha : Bool} {base : Val} (c : Invocation sha base) : (layout c.cpu).Valid := by
  refine ⟨c.inputValid, c.outputValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scratch_region]; exact slice_valid _ _ _ c.stackValid (by change _ ≤ 312; decide) (by decide)
  · intro p ⟨scratch, input⟩; exact c.stackInput p ⟨scratch_inside c p scratch, input⟩
  · intro p ⟨scratch, output⟩; exact c.stackOutput p ⟨scratch_inside c p scratch, output⟩
  · intro p ⟨spill, input⟩; exact c.stackInput p ⟨spill_inside c p spill, input⟩
  · intro p ⟨spill, output⟩; exact c.stackOutput p ⟨spill_inside c p spill, output⟩
  · rw [scratch_region]
    exact slices_disjoint (stackRegion c.cpu) 0 64 64 192 c.stackValid
      (by decide) (by change _ ≤ 312; decide) (by decide) (by decide)

private theorem mov_eq (d r : GPR) : mov d r = Crypto.Poly1305.X86_64.move d r := rfl

def afterCapture (s : Cpu) : Cpu :=
  let q := enteredCaller s 200#64 7
  {q with regs := (q.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdi)
          rip := s.rip + 23#64}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) : captured s = afterCapture s := by
  let q := enteredCaller s 200#64 7
  obtain ⟨status, pc, regs, mem⟩ := entered_caller_state s 200#64 7
  have wake : q.ms = none := status.trans live
  rw [captured, capture, Crypto.Poly1305.X86_64.execute_append, caller_enter_execution s _ _ live]
  simp (config := {decide := true}) [mov_eq, execute, Crypto.Poly1305.X86_64.move_effect,
    wake, status, live, afterCapture, pc, regs, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem pointers_captured (s : Cpu) (live : s.ms = none) : Pointers s (captured s) := by
  rw [capture_effect s live]
  obtain ⟨_, _, regs, _⟩ := entered_caller_state s 200#64 7
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [afterCapture, layout, regs, Regs.get_set_same, Regs.get_set_ne,
      callerStack, BitVec.sub_sub]

structure WordsPlaced {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (entry : Cpu) : Prop where
  left : entry.regs.get .rdi = (Left site).base (layout c.cpu)
  right : entry.regs.get .rsi = (Right site).base (layout c.cpu)
  output : entry.regs.get .rdx = (Destination site).base (layout c.cpu)

end Crypto.BlsFp2SquareStandard.X86_64
