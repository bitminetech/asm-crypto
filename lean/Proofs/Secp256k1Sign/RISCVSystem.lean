import Proofs.Secp256k1Sign.RISCVPlatform

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance loop reference tested framed expected

variable {base events} {s t : CPU}

theorem MacPath.system_frame {j c} (path : MacPath base j s c events t) :
    SystemFrame base s t := by
  cases path with
  | run h l k => exact .join (.join (.parent l) (.digest h)) (.parent k)

theorem RefreshPath.system_frame {d e st tail byte} (path : RefreshPath base s d e st tail byte events t) :
    SystemFrame base s t := by
  cases path with
  | run _ p q => exact .join p.system_frame q.system_frame

theorem FirstPath.system_frame {d e tail} (path : FirstPath base s d e tail events t) :
    SystemFrame base s t := by
  cases path with
  | run f p k _ _ => exact .join (.join (.parent f) p.system_frame) (.parent k)

theorem SeedPath.system_frame {d e tail} (path : SeedPath base s d e tail events t) :
    SystemFrame base s t := by
  cases path with
  | run p q k _ => exact .join (.join p.system_frame q.system_frame) (.parent k)

theorem GeneratorPath.system_frame {k} (path : GeneratorPath base s k events t) :
    SystemFrame base s t := by
  cases path with
  | run _ p q =>
    exact .join (.join (.parent p.launch) (.product p.child)) (.join (.parent q.launch) (.inverse q.child))

theorem CandidatePath.system_frame {d e z} (path : CandidatePath base s d e z events t) :
    SystemFrame base s t := by
  cases path with
  | run _ f p => exact .join (.parent f) p.system_frame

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

theorem Calculation.system_frame {d e nonce} (path : Calculation base s d e nonce events t) :
    SystemFrame base s t := by
  cases path with
  | path _ f p _ => exact .join (.parent f) p.system_frame

theorem DrawPath.system_frame {d e z} (path : DrawPath base s d e z events t) :
    SystemFrame base s t := by
  cases path with
  | run p q f => exact .join (.join p.system_frame q.system_frame) (.parent f.run)

theorem Trial.system_frame {d e n st z} (path : Trial base s d e n st z events t) :
    SystemFrame base s t := by
  cases path with
  | run _ p q => exact .join p.system_frame q.system_frame

theorem RetryPath.system_frame {d e n st z} (path : RetryPath base s d e n st z events t) :
    SystemFrame base s t := by
  cases path with
  | run _ f q => exact .join (.parent f) q.system_frame

theorem RoundPath.system_frame {d e n st z} (path : RoundPath base s d e n st z events t) :
    SystemFrame base s t := by
  cases path with
  | run p q f _ => exact .join (.join p.system_frame q.system_frame) (.parent f)

theorem LoopPath.system_frame {d e n st z} (path : LoopPath base d e n s st z events t) :
    SystemFrame base s t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.system_frame ih

theorem BodyPath.system_frame {d e key hash} (path : BodyPath base s d e key hash events t) :
    SystemFrame base s t := by
  cases path with
  | run p q => exact .join p.system_frame q.system_frame

theorem MiddlePath.system_frame {d e key hash} (path : MiddlePath base s d e key hash events t) :
    SystemFrame base s t := by
  cases path with
  | run f p _ => exact .join (.parent f) p.system_frame

theorem AcceptedPath.system_frame (path : AcceptedPath base s events t) :
    SystemFrame base s t := by
  cases path with
  | run f p k _ _ => exact .join (.join (.parent f) p.system_frame) (.parent k)

theorem SignPath.system_frame (path : SignPath base s events t) :
    SystemFrame base s t := by
  cases path with
  | reject p _ => exact .parent p
  | accept p => exact p.system_frame

end Crypto.Secp256k1.Sign.RISCV64
