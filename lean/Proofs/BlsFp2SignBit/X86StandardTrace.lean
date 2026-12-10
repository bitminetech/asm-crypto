import Proofs.BlsFp2SignBit.X86StandardPath

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (rangeEvents frame_return_events)

def SamePublic {base : Val} (a b : Invocation base) : Prop :=
  stack a.cpu = stack b.cpu ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu)

private theorem sign_slot_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    (localSign a.cpu).base = (localSign b.cpu).base := by
  rw [local_sign_address, local_sign_address, same.1]

private theorem coefficient_public {base : Val} {a b : Invocation base} (same : SamePublic a b) (upper : Bool) :
    (coefficient a.cpu upper).base = (coefficient b.cpu upper).base := by
  simp only [coefficient, Crypto.HMACSHA256.regionSlice, same.2.1]

private theorem child_public {base : Val} {a b : Invocation base} {s t : Cpu} {upper : Bool}
    (same : SamePublic a b) (g : ChildPoint a upper s) (h : ChildPoint b upper t)
    (link : s.mem.readSize .q (stack s) = t.mem.readSize .q (stack t)) :
    Crypto.BlsFpSignBit.X86_64.StandardCall.SamePublic g.invocation h.invocation := by
  refine ⟨?_, ?_, ?_, link⟩
  · change stack s = stack t
    rw [g.sp, h.sp, same.1]
  · change s.regs.get .rdi = t.regs.get .rdi
    rw [g.input, h.input, coefficient_public same upper]
  · change s.regs.get .rsi = t.regs.get .rsi
    rw [g.output, h.output, sign_slot_public same]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem public_trace {base : Val} {a b : Invocation base}
    (same : SamePublic a b) {s t u v : Cpu} {l₁ l₂ r₁ r₂ : List Event}
    (l : Path a s t l₁ l₂) (r : Path b u v r₁ r₂) :
    events a s t l₁ l₂ = events b u v r₁ r₂ := by
  have slot := sign_slot_public same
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
    change rangeEvents beforeSecond s = rangeEvents beforeSecond u
    rw [second_observations _ l.middleReady.live, second_observations _ r.middleReady.live,
      l.middleReady.ip, r.middleReady.ip, l.middleReady.sp, r.middleReady.sp, slot]
  have secondEdge : callEvent (secondArgs s) secondCall = callEvent (secondArgs u) secondCall := by
    have pc (z : Cpu) : (secondArgs z).rip = z.rip + 12#64 := rfl
    have sp₁ : (secondArgs s).regs.get .rsp = stack a.cpu - 56#64 := second_stack l.middleReady
    have sp₂ : (secondArgs u).regs.get .rsp = stack b.cpu - 56#64 := second_stack r.middleReady
    simp only [callEvent, pc, l.middleReady.ip, r.middleReady.ip, sp₁, sp₂, same.1]
  have select : observations selectSign t = observations selectSign v := by
    rw [suffix_observations _ l.tailReady.live, suffix_observations _ r.tailReady.live, l.tailReady.ip, r.tailReady.ip,
      show t.regs.get .rsp = _ from l.tailReady.sp, show v.regs.get .rsp = _ from r.tailReady.sp,
      l.tailReady.input, r.tailReady.input, l.tailReady.output, r.tailReady.output, slot, same.2.1, same.2.2.1]
  have leave : observations (Crypto.HMACSHA256.X86_64.returnCode 8 4) (selectedState t) =
      observations (Crypto.HMACSHA256.X86_64.returnCode 8 4) (selectedState v) := by
    change Crypto.HMACSHA256.X86_64.rangeEvents
      (Crypto.HMACSHA256.X86_64.returnCode Crypto.HMACSHA256.X86_64.HmacRoutine.key.locals
        Crypto.HMACSHA256.X86_64.HmacRoutine.key.allocLength) (selectedState t) = _
    rw [frame_return_events .key _ l.selection.live]
    rw [show observations (Crypto.HMACSHA256.X86_64.returnCode 8 4) (selectedState v) =
      Crypto.HMACSHA256.X86_64.frameReturnEvents .key (selectedState v).rip ((selectedState v).regs.get .rsp) from
        frame_return_events .key _ r.selection.live]
    rw [l.selection.ip, r.selection.ip, show (selectedState t).regs.get .rsp = _ from l.selection.sp,
      show (selectedState v).regs.get .rsp = _ from r.selection.sp, slot]
  rw [events, events, start, firstEdge, one, middle, secondEdge, two, select, leave]

end Crypto.BlsFp2SignBit.X86_64.StandardCall
