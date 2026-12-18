import Proofs.BlsG2Decode.RISCVTrackCalls
import Proofs.BlsG2Decode.RISCVPath

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops)
open Crypto.BlsG1Decode.RISCV64 (Projection NativeRun NoWrite)
open Crypto.BlsFpInverse.RISCV64.Standard (linkInstruction linkStep callEvents)

variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.BlsClearCofactor.RISCV64 (Included Ambient Permits)
open Crypto.BlsG2Uncompress.RISCV64 (scope Invocation SailExecution ImageResult OwnedEvents)
open Crypto.BlsG2InSubgroup.RISCV64 (Resources.Environment Complete)

variable {outer inner : BorrowScope} {ctx : Ambient outer} {base : Addr}

def nested (ctx : Ambient outer) (inc : Included inner outer) (start : Nat) : Ambient inner where
  schedule := ⟨fun i => ctx.schedule.advance (start + i),
    fun i x p hit => ctx.schedule.preserves (start + i) x p (inc.protectedAt p hit)⟩
  event i := ctx.event (start + i)
  permitted i := ctx.restricted_event inc (start + i)
  ram p hit := ctx.ram p (inc.protectedAt p hit)

theorem Tracked.local_frame {sched : MemorySchedule outer.protected}
    (run : Tracked sched tick m s e n t) (access : Permits inner e)
    (p : Addr) (held : outer.protected p) (away : ¬ inner.exclusive p) : t.mem.cells p = s.mem.cells p :=
  run.frame p held (fun row h a hit write => away ((access row h a hit).2.1 p write))

def parserEnv (c : Invocation base) (ctx : Ambient outer) (inc : Included (scope base c.cpu) outer)
    (start : Nat) (board : ScalarBoard m) (state : StateAgrees m c.cpu) : c.Environment :=
  let child := nested ctx inc start
  ⟨child.schedule, child.event, child.permitted, m, board, state, child.ram⟩

structure Borrowed (outer inner : BorrowScope) (env : MemorySchedule outer.protected) (i : Nat)
    (m : Machine) (s : CPU) (e : List (List Access)) (n : Machine) (t : CPU) : Prop where
  path : Path outer env i m s e n t
  frame : ∀ p, outer.protected p → ¬inner.exclusive p → t.mem.cells p = s.mem.cells p

theorem parser_path {c : Invocation base} {inc : Included (scope base c.cpu) outer}
    {board : ScalarBoard m} {state : StateAgrees m c.cpu}
    (run : SailExecution c (parserEnv c ctx inc tick board state) e t)
    (access : OwnedEvents (scope base c.cpu) e) :
    ∃ n, Borrowed outer (scope base c.cpu) ctx.schedule tick m c.cpu e n t := by
  obtain ⟨last, _, path, view, stable⟩ := run
  have full : Tracked ctx.schedule tick m c.cpu e last t :=
    (track_parser path).shift ctx.schedule tick (fun _ => rfl)
  exact ⟨last, ⟨⟨full, view, stable, inc.permissions access⟩, full.local_frame access⟩⟩

def predicateEnv (c : BlsG2InSubgroup.RISCV64.Resources base) (ctx : Ambient outer)
    (inc : Included (BlsG2InSubgroup.RISCV64.scopeAt c.cpu) outer)
    (start : Nat) (board : ScalarBoard m) (state : StateAgrees m c.cpu) : c.Environment :=
  ⟨nested ctx inc start, m, board, state⟩

theorem predicate_path {c : BlsG2InSubgroup.RISCV64.Resources base}
    {inc : Included (BlsG2InSubgroup.RISCV64.scopeAt c.cpu) outer}
    {board : ScalarBoard m} {state : StateAgrees m c.cpu}
    (run : Complete (predicateEnv c ctx inc tick board state) s e) :
    ∃ last out, Borrowed outer (BlsG2InSubgroup.RISCV64.scopeAt c.cpu) ctx.schedule tick m c.cpu e last out ∧
      BorrowAgreement outer.protected s out := by
  obtain ⟨last, out, retired⟩ := run.history
  have full : Tracked ctx.schedule tick m c.cpu e last out :=
    (track_subgroup retired.path).shift ctx.schedule tick (fun _ => rfl)
  have frame := full.local_frame retired.permitted
  refine ⟨last, out, ⟨⟨full, retired.live.state, retired.stable, inc.permissions retired.permitted⟩, frame⟩, ?_⟩
  exact BlsClearCofactor.RISCV64.extend (.refl _ _) retired.live.agree run.frame frame

#print axioms Tracked.local_frame
#print axioms parser_path
#print axioms predicate_path

end Crypto.BlsG2Decode.RISCV64
