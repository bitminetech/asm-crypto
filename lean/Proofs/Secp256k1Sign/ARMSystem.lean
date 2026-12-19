import Proofs.Secp256k1Sign.ARMPlatform

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runDecoded decodedEvents advance loop reference tested framed expected

open Crypto.HMACSHA256.ARM64 (FinishPlatform)

def SystemFrame (_base : BitVec 64) (s t : State) : Prop := FinishPlatform s t

section
variable {base s t u ev}

theorem SystemFrame.empty : SystemFrame base s s := FinishPlatform.refl _

theorem SystemFrame.join (a : SystemFrame base s u) (b : SystemFrame base u t) :
    SystemFrame base s t := FinishPlatform.trans b a

theorem SystemFrame.parent {os} (p : Crypto.ARM64.Linked.LinkedExecution (program os base) s ev t) :
    SystemFrame base s t := caller_platform p

theorem SystemFrame.product {os}
    (p : Crypto.ARM64.Linked.LinkedExecution (PointMul.ARM64.imageAt (base + destination os .multiply)) s ev t) :
    SystemFrame base s t := product_platform p

theorem SystemFrame.inverse {os}
    (p : Crypto.ARM64.Linked.LinkedExecution (PointAffine.ARM64.imageAt (base + destination os .affine)) s ev t) :
    SystemFrame base s t := inverse_platform p

theorem SystemFrame.field {os j v b} (_p : LeafPath os base j s v b) :
    SystemFrame base (scalarEntry os j s) (leafOut os j s) := field_platform j _

theorem SystemFrame.digest {fast os a fp j c o} (p : MacCore fast os base a fp j s c ev o) :
    SystemFrame base (macEntry os j s) o.cpu := p.result.platform

end

variable {fast os base a fpcr events} {s t : State}

theorem MacPath.system_frame {j c} (path : MacPath fast os base a fpcr j s c events t) :
    SystemFrame base s t := by
  cases path with
  | run h l k => exact .join (.join (.parent l) (.digest h)) (.parent k)

theorem RefreshPath.system_frame {d e st tail byte} (path : RefreshPath fast os base a fpcr s d e st tail byte events t) :
    SystemFrame base s t := by
  cases path with
  | run _ p q => exact .join p.system_frame q.system_frame

theorem FirstPath.system_frame {d e tail} (path : FirstPath fast os base a fpcr s d e tail events t) :
    SystemFrame base s t := by
  cases path with
  | run p q k _ => exact .join (.join p.system_frame q.system_frame) (.parent k)

theorem SeedPath.system_frame {d e tail} (path : SeedPath fast os base a fpcr s d e tail events t) :
    SystemFrame base s t := by
  cases path with
  | run p q k _ => exact .join (.join p.system_frame q.system_frame) (.parent k)

theorem GeneratorPath.system_frame {k} (path : GeneratorPath os base s k events t) :
    SystemFrame base s t := by
  cases path with
  | run _ p q =>
    exact .join (.join (.parent p.launch) (.product p.child)) (.join (.parent q.launch) (.inverse q.child))

theorem CandidatePath.system_frame {d e z} (path : CandidatePath os base s d e z events t) :
    SystemFrame base s t := by
  cases path with
  | run _ f p => exact .join (.parent f) p.system_frame

theorem ScalarPath.system_frame {j v} (path : ScalarPath os base j s v events t) :
    SystemFrame base s t := by
  cases path with
  | @leaf j s v b f =>
    exact .join (.parent f.launch) (.field f)
  | power f => exact .join (.parent f.launch) (.inverse f.child)

theorem ScalarRun.system_frame {js v} (path : ScalarRun os base js s v events t) :
    SystemFrame base s t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.system_frame ih

theorem Calculation.system_frame {d e nonce} (path : Calculation os base s d e nonce events t) :
    SystemFrame base s t := by
  cases path with
  | path _ f p _ => exact .join (.parent f) p.system_frame

theorem DrawPath.system_frame {d e z} (path : DrawPath os base s d e z events t) :
    SystemFrame base s t := by
  cases path with
  | run p q f => exact .join (.join p.system_frame q.system_frame) (.parent f.run)

theorem Trial.system_frame {d e n st z} (path : Trial fast os base a fpcr s d e n st z events t) :
    SystemFrame base s t := by
  cases path with
  | run _ p q => exact .join p.system_frame q.system_frame

theorem RetryPath.system_frame {d e n st z} (path : RetryPath fast os base a fpcr s d e n st z events t) :
    SystemFrame base s t := by
  cases path with
  | run _ f q => exact .join (.parent f) q.system_frame

theorem RoundPath.system_frame {d e n st z} (path : RoundPath fast os base a fpcr s d e n st z events t) :
    SystemFrame base s t := by
  cases path with
  | run p q f _ => exact .join (.join p.system_frame q.system_frame) (.parent f)

theorem LoopPath.system_frame {d e n st z} (path : LoopPath fast os base a fpcr d e n s st z events t) :
    SystemFrame base s t := by
  induction path with
  | done => exact .empty
  | next p _ ih => exact .join p.system_frame ih

theorem BodyPath.system_frame {d e key hash} (path : BodyPath fast os base a fpcr s d e key hash events t) :
    SystemFrame base s t := by
  cases path with
  | run p q => exact .join p.system_frame q.system_frame

theorem MiddlePath.system_frame {d e key hash} (path : MiddlePath fast os base a fpcr s d e key hash events t) :
    SystemFrame base s t := by
  cases path with
  | run f p _ => exact .join (.parent f) p.system_frame

theorem AcceptedPath.system_frame (path : AcceptedPath fast os base a fpcr s events t) :
    SystemFrame base s t := by
  cases path with
  | run f p k _ _ => exact .join (.join (.parent f) p.system_frame) (.parent k)

theorem SignPath.system_frame (path : SignPath fast os base a fpcr s events t) :
    SystemFrame base s t := by
  cases path with
  | reject p _ => exact .parent p
  | accept p => exact p.system_frame

end Crypto.Secp256k1.Sign.ARM64
