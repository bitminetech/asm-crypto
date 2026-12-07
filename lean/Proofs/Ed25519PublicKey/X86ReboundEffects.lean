import Proofs.Ed25519PublicKey.X86ReboundSHAReplay
import Proofs.Ed25519PublicKey.X86LinkedEffects

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree ObservedByte platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses authorized_event)

private theorem entitled {scope authority s i data}
    (rights : ScopedAuthority scope authority) (granted : PermittedAccesses authority s i data) :
    CallAccess scope (ReportedAccess s.rip i data) :=
  authorized_event (event := (s.rip, i, data)) rights (fun p h => (granted.1 p h).2)
    (fun a seen p h => (granted.2 a seen p h).2)

theorem Replay.platform {windows base authority s t events}
    (path : Replay windows base authority s events t) :
    platformState t = platformState s := by
  induction path with
  | nil => rfl
  | step _ _ form _ _ later => exact later.trans form.effects.1

theorem Replay.borrowed {windows base authority s out events scope}
    (path : Replay windows base authority s events out) (rights : ScopedAuthority scope authority) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step _ _ _ granted _ ih =>
    intro e present
    rcases List.mem_cons.mp present with rfl | later
    · exact entitled rights granted
    · exact ih e later

theorem Replay.frame {windows base authority s t events}
    (path : Replay windows base authority s events t) (p : Val)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : t.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step s out i data events routine fetched form granted rest ih =>
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 s.mem (fun _ _ => rfl)
    have preserved : (X86.step i s).mem.read p = s.mem.read p := by
      rw [memory]
      exact effect.frame s.mem p (fun hit => outside _ List.mem_cons_self (footprint p hit))
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans preserved


theorem Replay.keepsReadOnly {windows base auth s out events}
    (path : Replay windows base auth s events out) (p : Val) (readOnly : ¬ auth.writable p) :
    out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step s out i data events routine fetched form granted rest ih =>
    obtain ⟨effect, footprint, memory, _⟩ := form.effects.2 s.mem (fun _ _ => rfl)
    have preserved : (X86.step i s).mem.read p = s.mem.read p := by
      rw [memory]
      apply effect.frame
      intro hit
      obtain ⟨a, present, mode, byte⟩ := footprint _ hit
      apply readOnly
      simpa only [mode, if_true] using (granted.2 a present p byte).2
    exact ih.trans preserved

end Crypto.Ed25519.PublicKey.X86_64.Rebound
