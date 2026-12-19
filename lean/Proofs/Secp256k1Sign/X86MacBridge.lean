import Proofs.Secp256k1Sign.X86SignerContext

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] Crypto.HMACSHA256.KeyProfile.x86Key Crypto.HMACSHA256.FinishProfile.x86Finish

variable {fast os base a j c events} {s t : Cpu}

theorem SignerContext.environment (h : SignerContext fast os base a s) (front : LaunchAccess os base a j s) :
    MacEnvironment fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) (macEntry os j s) a := by
  have text := h.mac.transfer (h.entry_stable front)
  have space := h.scalar.data.shape.space
  have lo := space.lower
  have hi := space.upper
  have path := launch_replay front
  have win := h.scalar.point.mul.window
  have inside := space.mac (by decide)
  have dir : (macEntry os j s).flags.df = false :=
    (congrArg (fun z => z.2.2.2.2.2) path.keeps_platform).trans h.direction
  exact ⟨by omega,by omega,space.aligned,fun p cell => text.away _ (inside p cell),
    fun p cell => ⟨(win.input p (inside p cell)).2,(win.output p (inside p cell)).2,
      (win.input p (inside p cell)).1⟩,
    dir,text.shaAligned,text.entryTextValid,text.keyTextValid,text.finishTextValid,text.shaTextValid,
    text.codeCanonical,by rw [front.called.link]; exact h.link j,text.shaRead,text.execute,
    text.entryLoaded,text.keyLoaded,text.finishLoaded,text.shaLoaded⟩

theorem SignerContext.invoke {k v tail} (h : SignerContext fast os base a s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (setupOffset j))
    (req : RequestReady (macKind j) (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx) k v tail) :
    ∃ t ev, MacPath fast os base a j s (request (macKind j) (s.regs.get .rbx) k v tail) ev t := by
  have front := h.launch live pc
  exact mac_path front (h.environment front) req h.mac.safe h.clear

theorem SignerContext.after_mac (h : SignerContext fast os base a s)
    (p : MacPath fast os base a j s c events t) : SignerContext fast os base a t := by
  have out := p.result
  have same := out.effect.stable h.scalar.data.shape.space (by decide)
  apply h.transfer _ out.stack same p.direction
  rw [out.stack,out.pool]
  exact h.scalar.transfer same

theorem SignerContext.after_draw {d e z} (h : SignerContext fast os base a s)
    (p : DrawPath os base a s d e z events t) : SignerContext fast os base a t := by
  have out := p.result
  exact h.transfer out.context out.stack out.stable (out.direction.trans h.direction)

end Crypto.Secp256k1.Sign.X86_64
