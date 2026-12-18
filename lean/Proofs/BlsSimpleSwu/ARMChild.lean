import Proofs.BlsSimpleSwu.ARMLocalMemory

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Address} {origin s t : State} {site : CallSite}

theorem LocalState.call (h : LocalState base origin s site.start) :
    LinkedExecution (imageAt base) s (invokeEventsAt site base (workingStack origin)) (entered site s) ∧
      Context base origin (entered site s) := by
  have invoke := invoke_segment site h.cursor.pc (h.context.loaded .wrapper) h.cursor.live
  have effect := entered_effect site base s h.cursor.pc
  rw [invoke_observations site base s h.cursor.pc, h.cursor.stack] at invoke
  exact ⟨invoke, h.context.advance invoke
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) effect.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) effect.memory)⟩

theorem child_return_aligned (c : Invocation base) (site : CallSite) :
    (base + BitVec.ofNat 64 (site.offset + 4)).toNat % 4 = 0 := by
  have aligned : base.toNat % 4 = 0 := by have := c.alignedPC; omega
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, aligned]
  cases site <;> decide

theorem stack_address_aligned (c : Invocation base) (delta : Address) (ok : delta.toNat % 8 = 0) :
    (workingStack c.cpu + delta).toNat % 8 = 0 := by
  have a := work_aligned c
  rw [work_base] at a
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, a, ok]

structure ChildExit (site : CallSite) (s t : State) : Prop where
  pc : t.pc = (entered site s).readReg64 .lr
  stack : t.sp = (entered site s).sp
  live : t.status = .Running
  output : t.readReg64 .x19 = (entered site s).readReg64 .x19
  input : t.readReg64 .x20 = (entered site s).readReg64 .x20
  table : t.readReg64 .x21 = (entered site s).readReg64 .x21

theorem LocalState.advance (c : Invocation base) (h : LocalState base c.cpu s site.start)
    (exit : ChildExit site s t) {ev : List InstructionObservation}
    (path : LinkedExecution (imageAt base) (entered site s) ev t)
    (keep : ∀ p, ¬(regionSlice (Crypto.BlsSimpleSwu.ARM64.frame c.cpu) 0 2336).Contains p →
      t.mem.cells p = (entered site s).mem.cells p) :
    LocalState base c.cpu t (site.offset + 4) := by
  have call := entered_effect site base s h.cursor.pc
  have outside (p : Address) (away : ¬(Crypto.BlsSimpleSwu.ARM64.frame c.cpu).Contains p) :
      t.mem.cells p = (entered site s).mem.cells p :=
    keep p (fun hit => away (local_inside c 0 2336 (by decide) hit))
  have ctx := (LocalState.call (site := site) h).2.advance path
    (fun p held => outside p (fun hit => c.separated p (.inr hit) (.inl held)))
    (fun p ⟨kind, held⟩ => outside p (fun hit => c.separated p (.inr hit) (.inr (.inr ⟨kind, held⟩))))
  refine ⟨⟨exit.pc.trans call.link, exit.stack.trans (call.stack.trans h.cursor.stack),
    exit.output.trans (call.output.trans h.cursor.outputPointer),
    exit.input.trans (call.input.trans h.cursor.inputPointer),
    exit.table.trans (call.table.trans h.cursor.table), exit.live⟩, ctx, ?_, ?_⟩
  · intro p saved
    rw [keep p (fun hit => local_disjoint c 0 2336 2336 96 (by decide) (by decide) p ⟨hit, saved⟩),
      call.memory]
    exact h.saved p saved
  · intro p away
    rw [outside p away, call.memory]
    exact h.frame p away

theorem nonsaved (c : Invocation base) (off len : Nat) (fits : off + len ≤ 2336) {p : Address}
    (held : (regionSlice (Crypto.BlsSimpleSwu.ARM64.frame c.cpu) off len).Contains p) :
    (regionSlice (Crypto.BlsSimpleSwu.ARM64.frame c.cpu) 0 2336).Contains p := by
  exact Crypto.HMACSHA256.regionSlice_subset _ off len 0 2336 (frame_valid c)
    (Nat.zero_le _) fits (by change 0 + 2336 ≤ 2432; decide) p held

theorem read_pair_same {m n : Arm64.Memory} {addr : Address}
    (ok : (Region.mk addr 96).Valid)
    (same : ∀ p, (Region.mk addr 96).Contains p → m.cells p = n.cells p) :
    readFp2 m addr = readFp2 n addr := by
  let area := Region.mk addr 96
  have low := words_of_same_cells area ok (by change 48 ≤ 96; decide) same
  have high := words_of_same_cells (regionSlice area 48 48)
    (Crypto.HMACSHA256.regionSlice_valid area 48 48 ok (by change 48 + 48 ≤ 96; decide)) (Nat.le_refl 48)
    (fun p here => same p (Crypto.HMACSHA256.regionSlice_inside area 48 48 ok (by change 48 + 48 ≤ 96; decide) p here))
  exact congrArg₂ BlsFp2Add.Coefficients.mk low high

#print axioms LocalState.call
#print axioms child_return_aligned
#print axioms stack_address_aligned
#print axioms LocalState.advance
#print axioms nonsaved
#print axioms read_pair_same

end Crypto.BlsSimpleSwu.ARM64
