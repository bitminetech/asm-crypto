import Proofs.BlsFp2Sqrt.ARMScalarOperands

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay call_state)
open Crypto.BlsFp2Mul (fieldRegion fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Inverse.ARM64 (ScalarResult)
open Crypto.BlsFp12Conjugate.ARM64 (move)

structure Cursor (base : Address) (origin now : State) (off : Nat) : Prop where
  pointers : Pointers base origin now
  context : Context base origin now
  pc : now.pc = base + BitVec.ofNat 64 off
  live : now.status = .Running

structure Updated (base : Address) (origin before after : State) (offset : Nat)
    (slotId : Fin 4) (value : Nat) : Prop where
  atNext : Cursor base origin after (offset + 4)
  valueStored : fieldValue after.mem (slot origin slotId).base = value
  unchanged : ∀ p, ¬(childArea origin).Contains p → ¬(slot origin slotId).Contains p →
    after.mem.cells p = before.mem.cells p
  norm : after.readReg64 .x21 = before.readReg64 .x21
  delta : after.readReg64 .x22 = before.readReg64 .x22

private theorem argument_flags {base : Address} {s : State} {site : CallSite}
    (member : site ∈ callSites) (pc : s.pc = base + BitVec.ofNat 64 site.start)
    (aligned : s.spAligned = true) :
    (called site s).readReg64 .x21 = s.readReg64 .x21 ∧
    (called site s).readReg64 .x22 = s.readReg64 .x22 := by
  have prepared := prepare_effect base site s member pc aligned
  unfold called CallSite.call
  rw [call_state]
  exact ⟨prepared.norm, prepared.delta⟩

theorem call_context {base : Address} {s : State} {events : List InstructionObservation} {site : CallSite}
    (c : Invocation base) (ctx : Context base c.cpu s) (call : Dispatch base c.cpu s site events) :
    Context base c.cpu (called site s) :=
  ctx.advance call.path (fun _ _ => congrArg (fun m : Arm64.Memory => m.cells _) call.memory)
    (fun _ _ => congrArg (fun m : Arm64.Memory => m.cells _) call.memory)
    (fun _ _ => congrArg (fun m : Arm64.Memory => m.cells _) call.memory)
    (fun _ _ => congrArg (fun m : Arm64.Memory => m.cells _) call.memory)

theorem complete_scalar {base : Address} (c : Invocation base) {s t : State} {site : CallSite}
    (before : Cursor base c.cpu s site.start)
    (member : site ∈ callSites)
    {front inner : List InstructionObservation}
    (entry : Dispatch base c.cpu s site front)
    (body : LinkedExecution (imageAt base) (called site s) inner t)
    (dest : Fin 4) (writes : site.firstArg = .work dest)
    {memory : Arm64.Memory} {value : Nat} (result : ScalarResult (called site s) t memory value)
    (frame : ∀ p, ¬(childArea c.cpu).Contains p → memory.cells p = (called site s).mem.cells p) :
    LinkedExecution (imageAt base) s (front ++ inner) t ∧
      Updated base c.cpu s t site.offset dest value := by
  have target : (called site s).readReg64 .x0 = (slot c.cpu dest).base := by
    rw [entry.entry.arg0, writes]
    rfl
  have direction := result.realized_value
  rw [target] at direction
  have unchanged (p : Address) (child : ¬(childArea c.cpu).Contains p) (slot : ¬(slot c.cpu dest).Contains p) :
      t.mem.cells p = s.mem.cells p := by
    have same := result.stored.outside p
    rw [target] at same
    change ¬(fieldRegion (Crypto.BlsFp2Sqrt.ARM64.slot c.cpu dest).base).Contains p at slot
    exact (same slot).trans ((frame p child).trans (congrArg (fun m : Arm64.Memory => m.cells p) entry.memory))
  have path := entry.path.append body
  have childInside (p : Address) (hit : (childArea c.cpu).Contains p) : (Crypto.BlsFp2Sqrt.ARM64.frame c.cpu).Contains p :=
    Crypto.HMACSHA256.regionSlice_inside _ _ _ (frame_valid c)
      (by change 0 + 1040 ≤ 1328; decide) p hit
  have ctx := before.context.advance path
    (fun p constants => unchanged p (fun hit => c.constantsDisjoint p (.inr (childInside p hit)) constants)
      (fun hit => c.constantsDisjoint p (.inr (slot_inside c dest p hit)) constants))
    (fun p input => unchanged p (fun hit => c.stackInput p ⟨childInside p hit, input⟩)
      (fun hit => c.stackInput p ⟨slot_inside c dest p hit, input⟩))
    (fun p saved => unchanged p (fun hit => child_saved_disjoint c p ⟨hit, saved⟩)
      (fun hit => slot_saved_disjoint c dest p ⟨hit, saved⟩))
    (fun p outside => unchanged p (fun hit => outside (childInside p hit))
      (fun hit => outside (slot_inside c dest p hit)))
  have args := argument_flags member before.pc (work_aligned c before.pointers)
  have held : Pointers base c.cpu t :=
    ⟨result.input.trans entry.entry.pointers.input, result.output.trans entry.entry.pointers.output,
      (result.kept.regs 23#5 (by decide)).trans entry.entry.pointers.exponent,
      result.sp.trans entry.entry.pointers.work⟩
  exact ⟨path, ⟨⟨held, ctx, result.pc.trans entry.entry.link, result.live.trans entry.entry.live⟩,
    direction, unchanged, (result.kept.regs 21#5 (by decide)).trans args.1,
    (result.kept.regs 22#5 (by decide)).trans args.2⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
