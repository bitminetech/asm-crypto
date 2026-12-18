import Proofs.BlsXmd.X86Schedule
import Proofs.BlsClearCofactor.X86Included

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsXmd (packet)

open Crypto.BlsXmd.X86_64
variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.BlsClearCofactor.X86_64 (Included Permits)
variable {outer : BorrowScope}

def DigestSchedule (c : Context) (env : Crypto.X86_64.Environment outer) (tick : Nat) (s : Cpu) (trace : List Event)
    (out : Cpu) : Prop :=
  let addr := c.sha
  if c.image.accelerated then
    ∃ events, Crypto.X86_64.SHA.runScheduled addr
      (Crypto.HMACSHA256.X86_64.acceleratedSHAEnvironment env) trace.length tick s = some (out, events) ∧
      trace = events.map recordSHA
  else ScheduledExecution addr env tick s trace out

theorem schedule_digest (inc : Included c.sc outer) (run : HashRun c a s t trace) (env : Crypto.X86_64.Environment outer) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed outer s.mem.read m.read) :
    ∃ final, DigestSchedule c env tick {s with mem := m} trace {t with mem := final} ∧
      KeepsBorrowed outer t.mem.read final.read ∧ Permits outer trace := by
  cases run with
  | scalar slow ran =>
    have access : Permits outer trace := by
      intro e i
      exact authorized_event (inc.rights c.grants)
        (fun p located => (ran.fetch _ ⟨e, i, located⟩).1)
        (fun a used p located => (ran.data _ i a used p located).2)
    obtain ⟨final, path, frame⟩ := ran.execution.schedule env access tick m same
    exact ⟨final, by simpa only [DigestSchedule, slow, Bool.false_eq_true, if_false] using path, frame, access⟩
  | sha fast ran holds stores =>
    obtain ⟨final, path, frame, access⟩ := Accelerated.schedule ran env (fun p h => inc.held p (holds p h))
      (fun p h => inc.owned p (stores p h)) tick m same
    refine ⟨final, ?_, frame, ?_⟩
    · simp only [DigestSchedule, fast, if_true, List.length_map]
      exact ⟨_, path, rfl⟩
    · intro e member
      obtain ⟨event, seen, rfl⟩ := List.mem_map.mp member
      exact access event seen


inductive WorkerSchedule (c : Context) (env : Crypto.X86_64.Environment outer) : Nat → Cpu → List Event → Cpu → Prop where
  | scalar {tick j s t log}
      (run : LinkedSchedule (family (part c j) (start c j)) c.auth env tick s log t) :
      WorkerSchedule c env tick s log t
  | hash {tick s t log} (run : DigestSchedule c env tick s log t) : WorkerSchedule c env tick s log t
  | append {tick s t u head tail} (first : WorkerSchedule c env tick s head t)
      (last : WorkerSchedule c env (tick + head.length) t tail u) :
      WorkerSchedule c env tick s (head ++ tail) u

theorem schedule_worker (inc : Included c.sc outer) (path : Path c s ev t) (env : Crypto.X86_64.Environment outer) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed outer s.mem.read m.read) :
    ∃ final, WorkerSchedule c env tick {s with mem := m} ev {t with mem := final} ∧
      KeepsBorrowed outer t.mem.read final.read ∧ Permits outer ev := by
  induction path generalizing tick m with
  | scalar h run =>
    obtain ⟨out,real,frame⟩ := run.scheduled env (inc.rights c.grants)
      (fun _ i hi => (inc.rights c.grants).exec _ (h.text.code i hi).2) tick m same
    exact ⟨out,.scalar real,frame,run.borrowed_accesses (inc.rights c.grants)⟩
  | hash run =>
    obtain ⟨out,real,frame,rights⟩ := schedule_digest inc run env tick m same
    exact ⟨out,.hash real,frame,rights⟩
  | @append s t u head tail _ _ left right =>
    obtain ⟨mid,h,e₁,a₁⟩ := left tick m same
    obtain ⟨out,g,e₂,a₂⟩ := right (tick+head.length) mid e₁
    exact ⟨out,.append h g,e₂,fun e he => (List.mem_append.mp he).elim (a₁ e) (a₂ e)⟩

#print axioms schedule_digest
#print axioms schedule_worker

end Crypto.BlsHashToG2Point.X86_64.Stages
