import Proofs.Ed25519PointEncode.X86NativeReplay

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.Ed25519.FePow.X86_64 (borrowScope)
open Crypto.Poly1305.X86_64 (ScheduledExecution Replay)
open Crypto.Ed25519.FePow.X86_64 (LinkedSchedule LinkedReplay)

def idle (scope : BorrowScope) : Environment scope where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem idle_state (scope : BorrowScope) (tick : Nat) (s : Cpu) :
    ({s with mem := (idle scope).memory tick s} : Cpu) = s := by cases s; rfl


private theorem mulSerial {bytes : List (Array UInt8)} {base : Val} {auth : Authority}
    {scope : BorrowScope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : ScheduledExecution bytes base auth (idle scope) tick s events out) :
    ∃ ops, Replay bytes base auth s ops events out := by
  induction run with
  | nil => exact ⟨[], .nil _⟩
  | step live fetched form seen rights tail ih =>
    rw [idle_state] at fetched ih
    obtain ⟨ops, h⟩ := ih
    exact ⟨_ :: ops, .step live fetched form seen rights h⟩

private theorem freezeSerial {bytes : List (Array UInt8)} {base : Val} {auth : Authority}
    {scope : BorrowScope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : Crypto.Ed25519.Freeze.X86_64.ScheduledExecution bytes base auth (idle scope) tick s events out) :
    ∃ ops, Crypto.Ed25519.Freeze.X86_64.Replay bytes base auth s ops events out := by
  induction run with
  | nil => exact ⟨[], .nil _⟩
  | step live fetched form seen rights tail ih =>
    rw [idle_state] at fetched ih
    obtain ⟨ops, h⟩ := ih
    exact ⟨_ :: ops, .step live fetched form seen rights h⟩

private theorem powerSerial {base : Val} {auth : Authority}
    {scope : BorrowScope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule base auth (idle scope) tick s events out) :
    LinkedReplay base auth s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen rights tail ih =>
    rw [idle_state] at fetched ih
    exact .step live fetched form seen rights ih

structure PowerStage {base : Val} (c : Invocation base) (aligned : PowerAlignment c)
    (out : Cpu) (events : List Event) : Prop where
  path : NativePath base c.auth (powerEntry c.cpu) events out
  bound : events.length ≤ Crypto.Ed25519.FePow.X86_64.instructionBound
  result : (powerCaller c aligned).Result out
  owns : ∀ e ∈ events, CallAccess (borrowScope (powerBase base) (powerEntry c.cpu))
    (ReportedAccess e.1 e.2.1 e.2.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem chosenPower {base : Val} (c : Invocation base) (aligned : PowerAlignment c)
    {t : Cpu} {events : List Event}
    (bound : events.length ≤ Crypto.Ed25519.FePow.X86_64.instructionBound)
    (run : LinkedReplay (powerBase base) (powerCaller c aligned).clipped.auth (powerEntry c.cpu) events t)
    (value : Crypto.Ed25519.FePow.X86_64.SerialResult (powerCaller c aligned).clipped t) :
    PowerStage c aligned t events := by
  let a := (powerCaller c aligned).clipped
  have result := Crypto.Ed25519.FePow.X86_64.ambient_rel_result a value run.platform
    t.mem (KeepsBorrowed.refl _ _)
  have original : ({t with mem := t.mem} : Cpu) = t := by cases t; rfl
  rw [original] at result
  have owned : ∀ e ∈ events, CallAccess (borrowScope (powerBase base) (powerEntry c.cpu))
      (ReportedAccess e.1 e.2.1 e.2.2) :=
    run.borrowed_accesses (scope := borrowScope (powerBase base) (powerEntry c.cpu)) a.permissions
  have replay : NativePath base c.auth (powerEntry c.cpu) events t :=
    NativePath.ofPower (base := base) run ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  exact ⟨replay, bound, result, owned⟩

theorem serialPower {base : Val} (c : Invocation base) (aligned : PowerAlignment c) :
    ∃ out events, PowerStage c aligned out events := by
  let caller := powerCaller c aligned
  obtain ⟨out, events, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.FePow.X86_64.ambient_result caller.clipped (idle _)
  exact ⟨out, events, .ofPower (powerSerial ran) ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩,
    bound, result, owned⟩

theorem serialMultiply {base : Val} {c : Invocation base} {s : Cpu} (aligned : PowerAlignment c)
    (x : Bool) (tail : FieldTail c (multiplyStage x) s) :
    ∃ out events, NativePath base c.auth ((multiplyStage x).called s) events out ∧
      events.length ≤ 157 ∧ Crypto.Ed25519.FeMul.X86_64.Standard.Result (multiplyCaller aligned x tail) out ∧
      events = Crypto.X25519.Mul.X86_64.publicEvents Crypto.Ed25519.FeMul.X86_64.program
        ((multiplyStage x).called s) ∧
      ∀ e ∈ events, CallAccess
        (Crypto.Ed25519.FeMul.X86_64.callScope (multiplyBase base) ((multiplyStage x).called s))
        (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, events, canonicalPath, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.FeMul.X86_64.Standard.scheduledMul (multiplyCaller aligned x tail) (idle _)
  obtain ⟨_, replay⟩ := mulSerial ran
  exact ⟨out, events, .ofMultiply replay, bound, result, Crypto.Ed25519.FeMul.X86_64.Standard.observes canonicalPath, owned⟩

theorem serialFreeze {base : Val} {c : Invocation base} {s : Cpu} (aligned : PowerAlignment c)
    (x : Bool) (tail : FieldTail c (freezeStage x) s) :
    ∃ out events, NativePath base c.auth ((freezeStage x).called s) events out ∧
      events.length ≤ 39 ∧ Crypto.Ed25519.Freeze.X86_64.Standard.Result (freezeCaller aligned x tail) out ∧
      (∃ a b, Crypto.Ed25519.Freeze.X86_64.Path (base := freezeBase base) (authority := c.auth)
        ((freezeStage x).called s) a b ∧ events = a ++ b) ∧
      ∀ e ∈ events, CallAccess
        (Crypto.Ed25519.Freeze.X86_64.Standard.callScope (freezeBase base) ((freezeStage x).called s))
        (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, a, b, canonicalPath, ran, bound, result, owned⟩ :=
    Crypto.Ed25519.Freeze.X86_64.Standard.scheduledFreeze (freezeCaller aligned x tail) (idle _)
  obtain ⟨_, replay⟩ := freezeSerial ran
  exact ⟨out, a ++ b, .ofFreeze replay, bound, result, ⟨a, b, canonicalPath, rfl⟩, owned⟩

end Crypto.Ed25519.PointEncode.X86_64
