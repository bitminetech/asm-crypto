import Proofs.Secp256k1Sign.ARMSignerContext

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
open Crypto.HMACSHA256.ARM64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

variable {fast os base a fpcr j c events} {s t : State}

theorem SignerContext.environment (h : SignerContext fast os base a s) (front : LaunchAccess os base j s) :
    MacEnvironment fast (macSystem os) (base + destination os .mac) (s.sp) (macEntry os j s) a := by
  have text := h.mac.transfer (h.entry_stable front)
  have space := h.scalar.data.shape.space
  have lo := space.lower
  have hi := space.upper
  have path := launch_replay front
  have win := h.scalar.point.mul.window.keep (linked_grants path)
  have inside := space.mac (by decide)
  exact ⟨by omega,by omega,space.aligned,fun p cell => text.away _ (inside p cell),
    fun p cell => ⟨(text.rights _ cell).1,win.input p (inside p cell)⟩,
    fun p cell => ⟨(text.rights _ cell).2,win.output p (inside p cell)⟩,
    text.entryValid,text.keyTextValid,text.finishTextValid,text.shaTextValid,
    text.shaRead,text.codeExecute,text.loaded,text.keyLoaded,text.finishLoaded,text.shaLoaded⟩

theorem SignerContext.invoke (fpcr : BitVec 32) {k v tail} (h : SignerContext fast os base a s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j))
    (req : RequestReady (macKind j) s.mem (s.sp) (s.readReg64 .x10) (s.readReg64 .x9) k v tail) :
    ∃ t ev, MacPath fast os base a fpcr j s (request (macKind j) (s.readReg64 .x10) k v tail) ev t := by
  have front := h.launch live pc
  exact mac_path fpcr front (h.environment front) req h.clear

theorem SignerContext.after_mac (h : SignerContext fast os base a s)
    (p : MacPath fast os base a fpcr j s c events t) : SignerContext fast os base a t := by
  have out := p.result
  have same := out.effect.stable h.scalar.data.shape.space (by decide)
  apply h.transfer _ out.stack same
  rw [out.stack,out.pool]
  exact h.scalar.transfer same (h.scalar.point.mul.window.keep p.grants)

theorem SignerContext.after_draw {d e z} (h : SignerContext fast os base a s)
    (p : DrawPath os base s d e z events t) : SignerContext fast os base a t := by
  have out := p.result
  exact h.transfer out.context out.stack out.stable

end Crypto.Secp256k1.Sign.ARM64
