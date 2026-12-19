import Proofs.Secp256k1Sign.RISCVInterleave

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
attribute [local irreducible] runOps observations advance loop reference tested framed expected Schedulable

variable {base events} {s t : CPU}

theorem MacPath.interleave {j c} (path : MacPath base j s c events t) :
    Schedulable base s events t := by
  cases path with
  | run h l k => exact .join (.join (.parent l) (.digest h)) (.parent k)

theorem RefreshPath.interleave {d e st tail byte} (path : RefreshPath base s d e st tail byte events t) :
    Schedulable base s events t := by
  cases path with
  | run _ p q => exact .join p.interleave q.interleave

theorem FirstPath.interleave {d e tail} (path : FirstPath base s d e tail events t) :
    Schedulable base s events t := by
  cases path with
  | run f p k _ _ => exact .join (.join (.parent f) p.interleave) (.parent k)

theorem SeedPath.interleave {d e tail} (path : SeedPath base s d e tail events t) :
    Schedulable base s events t := by
  cases path with
  | run p q k _ => exact .join (.join p.interleave q.interleave) (.parent k)

theorem GeneratorPath.interleave {k} (path : GeneratorPath base s k events t) :
    Schedulable base s events t := by
  cases path with
  | run _ p q =>
    exact .join (.join (.parent p.launch) (.product p.child)) (.join (.parent q.launch) (.inverse q.child))

theorem CandidatePath.interleave {d e z} (path : CandidatePath base s d e z events t) :
    Schedulable base s events t := by
  cases path with
  | run _ f p => exact .join (.parent f) p.interleave

theorem ScalarPath.interleave {j v} (path : ScalarPath base j s v events t) :
    Schedulable base s events t := by
  cases path with
  | @leaf j s v b f =>
    exact .join (.parent f.launch) (.field (j := j) f.start.input.right f.child)
  | power f => exact .join (.parent f.launch) (.inverse f.child)

theorem ScalarRun.interleave {js v} (path : ScalarRun base js s v events t) :
    Schedulable base s events t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.interleave ih

theorem Calculation.interleave {d e nonce} (path : Calculation base s d e nonce events t) :
    Schedulable base s events t := by
  cases path with
  | path _ f p _ => exact .join (.parent f) p.interleave

theorem DrawPath.interleave {d e z} (path : DrawPath base s d e z events t) :
    Schedulable base s events t := by
  cases path with
  | run p q f => exact .join (.join p.interleave q.interleave) (.parent f.run)

theorem Trial.interleave {d e n st z} (path : Trial base s d e n st z events t) :
    Schedulable base s events t := by
  cases path with
  | run _ p q => exact .join p.interleave q.interleave

theorem RetryPath.interleave {d e n st z} (path : RetryPath base s d e n st z events t) :
    Schedulable base s events t := by
  cases path with
  | run _ f q => exact .join (.parent f) q.interleave

theorem RoundPath.interleave {d e n st z} (path : RoundPath base s d e n st z events t) :
    Schedulable base s events t := by
  cases path with
  | run p q f _ => exact .join (.join p.interleave q.interleave) (.parent f)

theorem LoopPath.interleave {d e n st z} (path : LoopPath base d e n s st z events t) :
    Schedulable base s events t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.interleave ih

theorem BodyPath.interleave {d e key hash} (path : BodyPath base s d e key hash events t) :
    Schedulable base s events t := by
  cases path with
  | run p q => exact .join p.interleave q.interleave

theorem MiddlePath.interleave {d e key hash} (path : MiddlePath base s d e key hash events t) :
    Schedulable base s events t := by
  cases path with
  | run f p _ => exact .join (.parent f) p.interleave

theorem AcceptedPath.interleave (path : AcceptedPath base s events t) :
    Schedulable base s events t := by
  cases path with
  | run f p k _ _ => exact .join (.join (.parent f) p.interleave) (.parent k)

theorem SignPath.interleave (path : SignPath base s events t) :
    Schedulable base s events t := by
  cases path with
  | reject p _ => exact .parent p
  | accept p => exact p.interleave

end Crypto.Secp256k1.Sign.RISCV64
