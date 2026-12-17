import Proofs.KzgG1Fft.ARMRoutes

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Session

def instructionBound (k : Nat) := reversalCost k + Loop.stageBudget k k * (8 * price) + 44

abbrev LocalPath (c : Context) := Walk c.base

namespace Joint
variable (j : Joint) {rom : Rom} (i : ∀ b, Installed rom (j.ctx b))

theorem route (b : Bool) {s t : State} {es : Events}
    (p : (network j.session).path b s es t) : LocalPath (j.ctx b) s es t := by
  change Walk j.session.base s es t at p
  rw [j.base_eq b] at p
  exact p

theorem reverse (b : Bool) {s t : State} {es : Events} (p : ReversePath (j.ctx b) s es t) :
    (network j.session).path b s es t := by
  change Walk j.session.base s es t
  rw [j.base_eq b]
  exact reverse_walk _ p

include i in
theorem local_paths :
    ∃ (T : States) (es : Events), (∀ b, LocalPath (j.ctx b) (j.ctx b).entry es (T b)) ∧
      es.length ≤ instructionBound (j.ctx false).k ∧ ∀ b, Result (j.ctx b) (T b) := by
  obtain ⟨T,es,p,h,g⟩ := j.execute (network j.session)
    (j.callees i _ (connections _)) (fun b => (i b).reversal)
    (fun b => j.reverse b)
  exact ⟨T,es,fun b => j.route b (p b),h,g⟩

end Joint

theorem local_pair {rom : Rom} {a b : Context} (same : Public a b)
    (ha : Admission rom a) (hb : Admission rom b) (ret : a.entry.readReg64 .lr = b.entry.readReg64 .lr) :
    ∃ u v es, LocalPath a a.entry es u ∧ LocalPath b b.entry es v ∧
      es.length ≤ instructionBound a.k ∧ Result a u ∧ Result b v := by
  let j : Joint := {
    ctx := fun side => if side then b else a
    same := same
    ready := by rintro (_|_) <;> [exact ha.ready; exact hb.ready]
    inputs := by rintro (_|_) <;> [exact ha.inputs; exact hb.inputs]
    alive := by rintro (_|_) <;> [exact ha.alive; exact hb.alive]
    link := by rintro (_|_) <;> [exact ha.link; exact hb.link]
    ret := ret }
  have placed (side : Bool) : Installed rom (j.ctx side) := by
    cases side
    · exact ha.images
    · exact hb.images
  obtain ⟨T,es,p,h,g⟩ := j.local_paths placed
  exact ⟨T false,T true,es,p false,p true,h,g false,g true⟩

#print axioms local_pair

end Crypto.Kzg.G1Fft.ARM64
