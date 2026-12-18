import Proofs.BlsXmd.X86Path

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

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

variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

abbrev Context.Environment (c : Context) := Crypto.X86_64.Environment c.sc

def ScheduledHash (c : Context) (env : c.Environment) (tick : Nat) (s : Cpu) (trace : List Event)
    (out : Cpu) : Prop :=
  let addr := c.sha
  if c.image.accelerated then
    ∃ events, Crypto.X86_64.SHA.runScheduled addr
      (Crypto.HMACSHA256.X86_64.acceleratedSHAEnvironment env) trace.length tick s = some (out, events) ∧
      trace = events.map recordSHA
  else ScheduledExecution addr env tick s trace out

def eventAccess (e : Event) : AccessEvent := ReportedAccess e.1 e.2.1 e.2.2

def Allowed (c : Context) (ev : List Event) := ∀ e ∈ ev, CallAccess c.sc (eventAccess e)

theorem HashRun.scheduled (run : HashRun c a s t trace) (env : c.Environment) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed c.sc s.mem.read m.read) :
    ∃ final, ScheduledHash c env tick {s with mem := m} trace {t with mem := final} ∧
      KeepsBorrowed c.sc t.mem.read final.read ∧ Allowed c trace := by
  cases run with
  | scalar slow ran =>
    have access : Allowed c trace := by
      intro e i
      exact authorized_event c.grants
        (fun p located => (ran.fetch _ ⟨e, i, located⟩).1)
        (fun a used p located => (ran.data _ i a used p located).2)
    obtain ⟨final, path, frame⟩ := ran.execution.schedule env access tick m same
    exact ⟨final, by simpa only [ScheduledHash, slow, Bool.false_eq_true, if_false] using path, frame, access⟩
  | sha fast ran holds stores =>
    obtain ⟨final, path, frame, access⟩ := Accelerated.schedule ran env holds stores tick m same
    refine ⟨final, ?_, frame, ?_⟩
    · simp only [ScheduledHash, fast, if_true, List.length_map]
      exact ⟨_, path, rfl⟩
    · intro e member
      obtain ⟨event, seen, rfl⟩ := List.mem_map.mp member
      exact access event seen


inductive Scheduled (c : Context) (env : c.Environment) : Nat → Cpu → List Event → Cpu → Prop where
  | scalar {tick j s t log}
      (run : LinkedSchedule (family (part c j) (start c j)) c.auth env tick s log t) :
      Scheduled c env tick s log t
  | hash {tick s t log} (run : ScheduledHash c env tick s log t) : Scheduled c env tick s log t
  | append {tick s t u head tail} (first : Scheduled c env tick s head t)
      (last : Scheduled c env (tick + head.length) t tail u) :
      Scheduled c env tick s (head ++ tail) u

theorem Path.scheduled (path : Path c s ev t) (env : c.Environment) (tick : Nat)
    (m : Mem) (same : KeepsBorrowed c.sc s.mem.read m.read) :
    ∃ final, Scheduled c env tick {s with mem := m} ev {t with mem := final} ∧
      KeepsBorrowed c.sc t.mem.read final.read ∧ Allowed c ev := by
  induction path generalizing tick m with
  | scalar h run =>
    obtain ⟨out,real,frame⟩ := run.scheduled env c.grants
      (fun _ i hi => c.grants.exec _ (h.text.code i hi).2) tick m same
    exact ⟨out,.scalar real,frame,run.borrowed_accesses c.grants⟩
  | hash run =>
    obtain ⟨out,real,frame,rights⟩ := run.scheduled env tick m same
    exact ⟨out,.hash real,frame,rights⟩
  | @append s t u head tail _ _ left right =>
    obtain ⟨mid,h,e₁,a₁⟩ := left tick m same
    obtain ⟨out,g,e₂,a₂⟩ := right (tick+head.length) mid e₁
    exact ⟨out,.append h g,e₂,fun e he => (List.mem_append.mp he).elim (a₁ e) (a₂ e)⟩

#print axioms HashRun.scheduled
#print axioms Path.scheduled

end Crypto.BlsXmd.X86_64
