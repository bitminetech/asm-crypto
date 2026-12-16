import Proofs.KzgFrToBytes.ARMEqual
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
namespace Crypto.Kzg.FrToBytes.ARM64.Nested

open Arm64 (State)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (code_view restrict_byte_read restrict_byte_write)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)


variable {base : Word} {parent : BorrowScope}

def CanRead (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu).protected p → outer.protected p
def CanUse (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu).exclusive p → outer.exclusive p

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open private Trace serial_path borrowedCall public_run transport_result from Proofs.KzgFrToBytes.ARMEqual
open private finished_frame from Proofs.KzgFrToBytes.ARMResult

structure Run (c : Invocation base) (env : BorrowEnvironment parent (fun _ => True))
    (tick : Nat) (fpcr : BitVec 32) (es : List InstructionObservation) (out : State) : Prop where
  path : LinkedSchedule (imageAt base) env tick c.cpu es out
  framed : FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨c.cpu,fpcr⟩ es ⟨out,fpcr⟩
  result : Result c out
  kept : ∀ p, parent.protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p
  access : ∀ e ∈ es, CallAccess parent (observedAccessEvent e)
  bound : es.length ≤ 268
  fixed : Trace c es

theorem public_events {c d : Invocation base} {es fs : List InstructionObservation}
    (same : SamePublic c d) (x : Trace c es) (y : Trace d fs) : es = fs := public_run same x y

theorem run (c : Invocation base) (env : BorrowEnvironment parent (fun _ => True))
    (tick : Nat) (fpcr : BitVec 32) (protect : CanRead c parent) (use : CanUse c parent) :
    ∃ es out, Run c env tick fpcr es out := by
  obtain ⟨seen, trace, path, bound, result⟩ := serial_path c
  obtain ⟨view, other, replay, _, _⟩ := serial_path (borrowedCall c)
  have same : SamePublic c (borrowedCall c) := ⟨rfl, rfl, rfl, rfl⟩
  have owned : ∀ e ∈ seen, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    rw [public_run same trace other]
    have limits := restricted_scope (scope base c.cpu) c.cpu.mem
    exact replay.borrowed_accesses ⟨limits.read, limits.exec, limits.write⟩
  have safe : ∀ e ∈ seen, CallAccess parent (observedAccessEvent e) := by
    intro e he
    have g := owned e he
    exact ⟨fun p h => protect p (g.1 p h),fun p h => use p (g.2.1 p h),g.2.2⟩
  obtain ⟨out, scheduled, cpu, held⟩ := path.scheduled_owned env safe tick c.cpu rfl (fun _ _ => rfl)
  refine ⟨seen,out,scheduled,lift_schedule scheduled fpcr,
    transport_result cpu (fun p hp => held p (protect p hp)) result, ?_,safe,bound,trace⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,child,mem,enc,ret⟩ := trace
  exact fun p hp off => (held p hp).symm.trans (finished_frame child enc ret mem p off)

end Crypto.Kzg.FrToBytes.ARM64.Nested
