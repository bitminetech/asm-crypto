import Proofs.Secp256k1Verify.RISCVPlatform

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] SystemFrame initialKey request framed tested expected entrance
variable {base events} {s t : CPU}

theorem ScalarPath.system_frame {j v} (path : ScalarPath base j s v events t) :
    SystemFrame base s t := by
  cases path with
  | @leaf j s v b f =>
    exact .join (.parent f.launch) (.field f)
  | power f => exact .join (.parent f.launch) (.inverse f.child)

theorem ScalarRun.system_frame {js v} (path : ScalarRun base js s v events t) :
    SystemFrame base s t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.system_frame ih

theorem PointPath.system_frame {j k q} (path : PointPath base s j k q events t) :
    SystemFrame base s t := by
  cases path with
  | run p l m n =>
    exact .join (.join (.join (.join (.parent p.launch) (.product p.child))
      (.join (.parent l.launch) (.product l.child)))
      (.join (.parent m.launch) (.product m.child)))
      (.join (.parent n.launch) (.inverse n.child))

theorem Calculation.system_frame {r z e q} (path : Calculation base s r z e q events t) :
    SystemFrame base s t := by
  cases path with
  | run f g _ => exact .join f.system_frame g.system_frame

theorem Computation.system_frame {d q} (path : Computation base s d q events t) :
    SystemFrame base s t := by
  cases path with
  | rejected w _ => exact .parent w.path
  | full w m =>
    cases m with
    | done calls c _ => exact .join (.parent w.path) (.join calls.system_frame (.parent c.replay))

theorem Decision.system_frame {d key} (path : Decision base s d key events t) :
    SystemFrame base s t := by
  cases path with
  | invalid _ => exact .empty
  | valid _ h => exact h.system_frame

theorem VerifyPath.system_frame (path : VerifyPath base s events t) :
    SystemFrame base s t := by
  cases path with
  | done h p l =>
    have w := ((h.cross p).ready l).1
    exact .join (.join (.join (.join (.parent h.toLaunch.replay) (.lift p.run))
      (.parent (h.keyStart p).replay)) l.system_frame) (.parent w.run.1)

end Crypto.Secp256k1.Verify.RISCV64
