import Proofs.BlsFp2Sgn0.X86ADXPath

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (rangeEvents frame_return_events)

def SamePublic {base : Val} (a b : Invocation base) : Prop :=
  stack a.cpu = stack b.cpu ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu)

private theorem scratch_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    (scratch a.cpu).base = (scratch b.cpu).base := by
  rw [scratch_address, scratch_address, same.1]

private theorem coefficient_public {base : Val} {a b : Invocation base} (same : SamePublic a b) (upper : Bool) :
    (coefficient a.cpu upper).base = (coefficient b.cpu upper).base := by
  simp only [coefficient, Crypto.HMACSHA256.regionSlice, same.2.1]

private theorem child_public {base : Val} {a b : Invocation base} {s t : Cpu} {upper : Bool}
    (same : SamePublic a b) (g : ChildPoint a upper s) (h : ChildPoint b upper t)
    (link : s.mem.readSize .q (stack s) = t.mem.readSize .q (stack t)) :
    Crypto.BlsFpCanonical.X86_64.ADX.SamePublic g.invocation h.invocation := by
  refine ⟨?_, ?_, ?_, link⟩
  · change stack s = stack t
    rw [g.sp, h.sp, same.1]
  · change s.regs.get .rdi = t.regs.get .rdi
    rw [g.input, h.input, coefficient_public same upper]
  · change s.regs.get .rsi = t.regs.get .rsi
    rw [g.output, h.output, scratch_public same]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem public_trace {base : Val} {a b : Invocation base}
    (same : SamePublic a b) {s t u v : Cpu} {l₁ l₂ r₁ r₂ : List Event}
    (l : Path a s t l₁ l₂) (r : Path b u v r₁ r₂) :
    events a s t l₁ l₂ = events b u v r₁ r₂ := by
  have slot := scratch_public same
  have one := l.firstTrace.same_public (child_public same l.first r.first
    ((first_return_slot a).trans (first_return_slot b).symm)) r.firstTrace
  have two := l.secondTrace.same_public (child_public same l.second r.second
    ((second_return_slot a s).trans (second_return_slot b u).symm)) r.secondTrace
  have start : observations beforeFirst a.cpu = observations beforeFirst b.cpu := by
    change rangeEvents beforeFirst a.cpu = rangeEvents beforeFirst b.cpu
    rw [first_observations _ a.live, first_observations _ b.live, a.pc, b.pc, same.1]
  have firstEdge : callEvent (entered a.cpu) firstCall = callEvent (entered b.cpu) firstCall := by
    have aa := first_facts a.cpu
    have bb := first_facts b.cpu
    have sp : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp := same.1
    simp only [callEvent, aa.pc, bb.pc, a.pc, b.pc, aa.stack, bb.stack, sp]
  have middle : observations beforeSecond s = observations beforeSecond u := by
    rw [second_observations _ l.middleReady.live, second_observations _ r.middleReady.live,
      l.middleReady.ip, r.middleReady.ip, show s.regs.get .rsp = _ from l.middleReady.sp,
      show u.regs.get .rsp = _ from r.middleReady.sp, slot]
  have secondEdge : callEvent (prepared s) secondCall = callEvent (prepared u) secondCall := by
    have pc₁ := (prepare_effect s l.middleReady.live).pc
    have pc₂ := (prepare_effect u r.middleReady.live).pc
    have sp₁ : (prepared s).regs.get .rsp = stack a.cpu - 104#64 := second_stack l.middleReady
    have sp₂ : (prepared u).regs.get .rsp = stack b.cpu - 104#64 := second_stack r.middleReady
    simp only [callEvent, pc₁, pc₂, l.middleReady.ip, r.middleReady.ip, sp₁, sp₂, same.1]
  have select : observations emit t = observations emit v := by
    rw [emit_observations _ l.tailReady.live, emit_observations _ r.tailReady.live, l.tailReady.ip, r.tailReady.ip,
      show t.regs.get .rsp = _ from l.tailReady.sp, show v.regs.get .rsp = _ from r.tailReady.sp,
      l.tailReady.output, r.tailReady.output, slot, same.2.2.1]
  have leave : observations (Crypto.HMACSHA256.X86_64.returnCode 56 4) (emitted t) =
      observations (Crypto.HMACSHA256.X86_64.returnCode 56 4) (emitted v) := by
    rw [restore_observations _ l.selection.live, restore_observations _ r.selection.live,
      l.selection.ip, r.selection.ip, l.selection.sp, r.selection.sp, slot]
  rw [events, events, start, firstEdge, one, middle, secondEdge, two, select, leave]

end Crypto.BlsFp2Sgn0.X86_64.ADX
