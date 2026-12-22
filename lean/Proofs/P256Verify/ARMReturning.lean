import Proofs.P256Verify.ARMLaunch
import Proofs.P256PointLoad.ARMAmbient
import Proofs.BlsFp12Mul.ARMViewReplay

namespace Crypto.P256.Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (Routine imageAt Invocation Resources clipped SamePublic
  OrdinaryReturn serial paired_returning)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem fetched_mem {p : Arm64.Program} {s : State} {op : Arm64.Instr}
    (h : p.fetchMem s.mem s.pc = some op) : Arm64.decode (s.mem.read32 s.pc) = some op := by
  unfold Arm64.Program.fetchMem at h
  split at h <;> [contradiction; skip]
  split at h <;> [contradiction; skip]
  split at h <;> [contradiction; exact h]

private theorem terminal (base : BitVec 64) (r : Routine) :
    (imageAt (liftBase base) r).fetch (base + 64#64) = none := by
  have layout : (imageAt (liftBase base) r).code = (imageAt 0 r).code ∧
      (imageAt (liftBase base) r).base = liftBase base + (imageAt 0 r).base := by
    cases r with
    | parent => exact ⟨rfl, (BitVec.add_zero _).symm⟩
    | arithmetic op => cases op <;> exact ⟨rfl, rfl⟩
  unfold Arm64.Program.fetch
  split
  · rfl
  rw [layout.2,liftBase,show ∀ d : BitVec 64, base + 64#64 -
      (base + destination (operation 0) + d) =
      64#64 - (destination (operation 0) + d) by intro d; bv_omega]
  unfold Arm64.Program.readWordOff
  unfold liftBase at layout; rw [layout.1]
  cases r with
  | parent => decide +kernel
  | arithmetic op => cases op <;> decide +kernel

private theorem same_trace {base : BitVec 64} {s t u : State} {a b : List InstructionObservation}
    (left : LinkedExecution (imageAt (liftBase base)) s a t)
    (right : LinkedExecution (imageAt (liftBase base)) s b u)
    (hl : t.pc = base + 64#64) (hr : u.pc = base + 64#64) : a = b := by
  induction left generalizing b with
  | nil =>
    cases right with
    | nil => rfl
    | step _ _ site => rw [hl, terminal] at site; contradiction
  | @step st out op r events allow live site fetched rest ih =>
    cases right with
    | nil => rw [hr,terminal] at site; contradiction
    | @step _ _ op' r' _ _ _ _ fetched' more =>
      have eq := Option.some.inj ((fetched_mem fetched).symm.trans (fetched_mem fetched'))
      cases eq
      exact congrArg (_ :: ·) (ih more hl)

theorem paired_loader {base : BitVec 64} {a b : Invocation (liftBase base)} (same : SamePublic a b)
    (link : a.cpu.readReg64 .lr = base + 64#64) :
    ∃ events outA outB, LinkedExecution (imageAt (liftBase base)) a.cpu events outA ∧
      LinkedExecution (imageAt (liftBase base)) b.cpu events outB ∧ OrdinaryReturn a outA ∧
      OrdinaryReturn b outB ∧ events.length ≤ 2300 := by
  obtain ⟨ea, left, la, ra, bound⟩ := serial a
  obtain ⟨eb, right, lb, rb, _⟩ := serial b
  obtain ⟨events, u, v, pa, pb, ua, vb⟩ := paired_returning same
  have linkB := same.returnAddress.symm.trans link
  have first := same_trace la pa (ra.restored.pc.trans link) (ua.trans link)
  have second := same_trace lb pb (rb.restored.pc.trans linkB) (vb.trans linkB)
  exact ⟨ea,left,right,la,(second.trans first.symm) ▸ lb,ra,rb,bound⟩

end Crypto.P256.Verify.ARM64
