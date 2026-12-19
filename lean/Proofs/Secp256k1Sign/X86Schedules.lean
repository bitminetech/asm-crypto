import Proofs.Secp256k1Sign.X86Interleave

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps parentTrace advance loop reference tested framed expected Schedulable

variable {fast os base a events} {s t : Cpu}

theorem MacPath.interleave {j c} (path : MacPath fast os base a j s c events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run h l k => exact .join (.join (.parent l) (.digest h)) (.parent k)

theorem RefreshPath.interleave {d e st tail byte} (path : RefreshPath fast os base a s d e st tail byte events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run _ p q => exact .join p.interleave q.interleave

theorem FirstPath.interleave {d e tail} (path : FirstPath fast os base a s d e tail events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run p q k _ => exact .join (.join p.interleave q.interleave) (.parent k)

theorem SeedPath.interleave {d e tail} (path : SeedPath fast os base a s d e tail events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run p q k _ => exact .join (.join p.interleave q.interleave) (.parent k)

theorem GeneratorPath.interleave {k} (path : GeneratorPath os base a s k events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run _ p q =>
    exact .join (.join (.parent p.launch) (.product p.child)) (.join (.parent q.launch) (.inverse q.child))

theorem CandidatePath.interleave {d e z} (path : CandidatePath os base a s d e z events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run _ f p => exact .join (.parent f) p.interleave

theorem ScalarPath.interleave {j v} (path : ScalarPath os base a j s v events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | @leaf j s v b f =>
    exact .join (.parent f.launch) (.field (j := j) f.child)
  | power f => exact .join (.parent f.launch) (.inverse f.child)

theorem ScalarRun.interleave {js v} (path : ScalarRun os base a js s v events t) :
    Schedulable fast os base a s events t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.interleave ih

theorem Calculation.interleave {d e nonce} (path : Calculation os base a s d e nonce events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | path _ f p _ => exact .join (.parent f) p.interleave

theorem DrawPath.interleave {d e z} (path : DrawPath os base a s d e z events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run p q f => exact .join (.join p.interleave q.interleave) (.parent f.run)

theorem Trial.interleave {d e n st z} (path : Trial fast os base a s d e n st z events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run _ p q => exact .join p.interleave q.interleave

theorem RetryPath.interleave {d e n st z} (path : RetryPath fast os base a s d e n st z events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run _ f q => exact .join (.parent f) q.interleave

theorem RoundPath.interleave {d e n st z} (path : RoundPath fast os base a s d e n st z events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run p q f _ => exact .join (.join p.interleave q.interleave) (.parent f)

theorem LoopPath.interleave {d e n st z} (path : LoopPath fast os base a d e n s st z events t) :
    Schedulable fast os base a s events t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.interleave ih

theorem BodyPath.interleave {d e key hash} (path : BodyPath fast os base a s d e key hash events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run p q => exact .join p.interleave q.interleave

theorem MiddlePath.interleave {d e key hash} (path : MiddlePath fast os base a s d e key hash events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run f p _ => exact .join (.parent f) p.interleave

theorem AcceptedPath.interleave (path : AcceptedPath fast os base a s events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | run f p k _ _ => exact .join (.join (.parent f) p.interleave) (.parent k)

theorem SignPath.interleave (path : SignPath fast os base a s events t) :
    Schedulable fast os base a s events t := by
  cases path with
  | reject p _ => exact .parent p
  | accept p => exact p.interleave

end Crypto.Secp256k1.Sign.X86_64
