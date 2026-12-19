import Proofs.Secp256k1Verify.ARMInterleave

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] Schedulable initialKey request framed tested expected entrance
variable {base events} {s t : State}

theorem ScalarPath.interleave {j v} (path : ScalarPath base j s v events t) :
    Schedulable base s events t := by
  cases path with
  | @leaf j s v b f =>
    have permit : (PointAdd.ARM64.fieldCode (fieldKind j)).all Crypto.Poly1305.ARM64.localInstruction = true := by
      rcases field_kind j with add|mul
      · rw [add]; decide +kernel
      · rw [mul]; decide +kernel
    have child := Crypto.ARM64.Linked.replay_linked
      (imageAt := fun _ : Unit => leafImage base j) (routine := ()) f.child permit
    exact .join (.parent f.launch) (.field (j := j) child)
  | power f => exact .join (.parent f.launch) (.inverse f.child)

theorem ScalarRun.interleave {js v} (path : ScalarRun base js s v events t) :
    Schedulable base s events t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.interleave ih

theorem PointPath.interleave {j k q} (path : PointPath base s j k q events t) :
    Schedulable base s events t := by
  cases path with
  | run p l m n =>
    exact .join (.join (.join (.join (.parent p.launch) (.product p.child))
      (.join (.parent l.launch) (.product l.child)))
      (.join (.parent m.launch) (.combine m.child)))
      (.join (.parent n.launch) (.inverse n.child))

theorem Calculation.interleave {r z e q} (path : Calculation base s r z e q events t) :
    Schedulable base s events t := by
  cases path with
  | run f g _ => exact .join f.interleave g.interleave

theorem Computation.interleave {d q} (path : Computation base s d q events t) :
    Schedulable base s events t := by
  cases path with
  | rejected w _ => exact .parent w.path
  | full w m =>
    cases m with
    | done calls c _ => exact .join (.parent w.path) (.join calls.interleave (.parent c.replay))

theorem Decision.interleave {d key} (path : Decision base s d key events t) :
    Schedulable base s events t := by
  cases path with
  | invalid _ => exact .empty
  | valid _ h => exact h.interleave

theorem VerifyPath.interleave (path : VerifyPath base s events t) :
    Schedulable base s events t := by
  cases path with
  | done h p l =>
    have w := ((h.cross p).ready l).1
    exact .join (.join (.join (.join (.parent h.toLaunch.replay) (.lift p.run))
      (.parent (h.keyStart p).replay)) l.interleave) (.parent w.run.1)

end Crypto.Secp256k1.Verify.ARM64
