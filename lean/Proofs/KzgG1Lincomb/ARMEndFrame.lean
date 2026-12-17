import Proofs.KzgG1Lincomb.ARMEntryTrace

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents_append savedRegister)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
variable {c d : Context} {s t : State}


structure Answer (c : Context) (s : State) : Prop where
  ready : Ready c s
  live : Live s
  stack : s.sp = c.frame.low
  pc : s.pc = c.base + 536#64
  saved : Saved c.entry s
  output : c.req.Result (view c.entry) (view s) (s.readReg64 .x0)
  rollback : s.readReg64 .x0 ≠ 0 → Crypto.Kzg.BatchInverse.Outside c.frame.area (view c.entry) (view s)
structure Link (c : Context) : Prop where
  aligned : c.entry.spAligned = true

theorem Answer.returned (a : Answer c s) (k : Link c) : RestoredFrame c.entry s := by
  have h := a.ready
  apply exit_effect a.saved h.layout.good a.stack k.aligned a.live
  intro j
  have r := caller_region_read _ _ (save_valid h.layout.good)
    (fun p hit => h.read p (.inr (h.saveArea p hit))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [h.layout.good.saved_eq] at r
  exact r

theorem Answer.exit_path (a : Answer c s) (k : Link c) :
    c.Path s (decodedEvents leave s) (exitState s) := by
  refine segment fragments.leaveOK a.pc a.ready.code ?_
  change (exitState s).status = .Running
  exact (a.returned k).live

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) (l : Link c) (r : Link d)
    (link : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
    decodedEvents leave s = decodedEvents leave t ∧ (decodedEvents leave s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.pc,b.pc,same.base]
  have sp : s.sp = t.sp := by exact a.stack.trans ((congrArg Stack.low same.stack).trans b.stack.symm)
  constructor
  · change decodedEvents leaveFrame s = decodedEvents leaveFrame t
    rw [(a.returned l).events,(b.returned r).events,pc,sp,link]
  · rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel

structure Result (c : Context) (t : State) : Prop where
  output : c.req.Result (view c.entry) (view t) (t.readReg64 .x0)
  rollback : t.readReg64 .x0 ≠ 0 → Crypto.Kzg.BatchInverse.Outside c.frame.area (view c.entry) (view t)
  pc : t.pc = c.entry.readReg64 .lr
  stack : t.sp = c.entry.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = c.entry.readReg64 (savedRegister i.val)

theorem Answer.result (a : Answer c s) (k : Link c) : Result c (exitState s) := by
  have h := a.returned k
  refine ⟨?_,?_,h.pc,h.stack,h.live,h.saved⟩
  change c.req.Result _ (view (Crypto.Kzg.G1Lincomb.ARM64.returned s)) ((Crypto.Kzg.G1Lincomb.ARM64.returned s).readReg64 .x0)
  case refine_2 =>
    change (Crypto.Kzg.G1Lincomb.ARM64.returned s).readReg64 .x0 ≠ 0 → Crypto.Kzg.BatchInverse.Outside c.frame.area (view c.entry) (view (Crypto.Kzg.G1Lincomb.ARM64.returned s))
    unfold view
    rw [h.memory,h.value]
    exact a.rollback
  all_goals
    unfold view
    rw [h.memory,h.value]
    first | exact a.output | exact a.rollback
#print axioms Answer.result
#print axioms Answer.exit_path
#print axioms exit_public

end Crypto.Kzg.G1Lincomb.ARM64
