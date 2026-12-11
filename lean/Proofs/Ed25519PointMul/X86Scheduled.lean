import Proofs.Ed25519PointMul.X86Result

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem schedule {base : Val} (c : Call base) (env : Environment (borrow base c.cpu))
    {serial : Cpu} {events : List Event} (path : NativePath base c.borrowed c.cpu events serial) :
    ∃ memory, ScheduledPath base c.auth env 0 c.cpu events {serial with mem := memory} ∧
      KeepsBorrowed (borrow base c.cpu) serial.mem.read memory.read := by
  obtain ⟨memory, run, kept⟩ := path.scheduled (scope := borrow base c.cpu) (fun _ h => Or.inl (Or.inl h)) c.scoped
    env 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at run
  exact ⟨memory, run.widen (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1), kept⟩

theorem actualResult {base : Val} (c : Call base) (env : Environment (borrow base c.cpu)) :
    ∃ out events, ScheduledPath base c.auth env 0 c.cpu events out ∧ events.length ≤ 878691 ∧
      SerialResult c out ∧ ∀ ev ∈ events, CallAccess (borrow base c.cpu) (ReportedAccess ev.1 ev.2.1 ev.2.2) := by
  obtain ⟨serial, events, path, count, boundary, _⟩ := serialResult c
  obtain ⟨memory, run, kept⟩ := schedule c env path
  have bytes : pointAt {serial with mem := memory} (outputRegion c.cpu).base =
      pointAt serial (outputRegion c.cpu).base := by
    apply pointAt_congr c.outputFits rfl
    intro p here
    exact kept p (.inr (.inr here))
  refine ⟨_, events, run, count, ⟨?_, boundary.pc, boundary.live, boundary.stack,
    boundary.status, boundary.saved, boundary.platform, ?_⟩, path.accesses c.scoped⟩
  · rw [bytes]
    exact boundary.result
  · intro p held away
    exact (kept p held).trans (boundary.frame p held away)

#print axioms actualResult

end Crypto.Ed25519.PointMul.X86_64
