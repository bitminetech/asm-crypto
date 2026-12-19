import Proofs.Secp256k1Sign.RISCVSignerContext

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.RISCV64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

variable {base j c events} {s t : CPU}

theorem SignerContext.environment (h : SignerContext base s) (front : LaunchAccess base j s) :
    MacEnvironment (base + destination .mac) (s.reg 2) (macEntry j s) := by
  have text := h.mac.transfer (h.entry_stable front)
  have space := h.scalar.data.shape.space
  have lo := space.lower
  have hi := space.upper
  have path := launch_replay front
  have win := linked_window path h.scalar.point.mul.window
  have inside := space.mac (by decide)
  have align := h.scalar.point.aligned
  have sites : ∀ k : MacIndex, (BitVec.ofNat 64 (site (macSite k))).toNat % 2 = 0 := by decide +kernel
  have link : (macEntry j s).reg 1#5 = base + BitVec.ofNat 64 (site (macSite j)) + 4#64 := front.called.link
  refine ⟨by omega,by omega,space.aligned,fun p cell hit => text.away p ⟨inside p cell,hit⟩,
    fun p cell => win.input p (inside p cell),fun p cell => win.output p (inside p cell),
    ?_,text.entryCode,text.keyCode,text.finishCode,text.shaCode⟩
  rw [link]
  have := sites j
  bv_omega

theorem SignerContext.invoke {k v tail} (h : SignerContext base s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j))
    (req : RequestReady (macKind j) s.mem (s.reg 2) (s.reg 6) (s.reg 5) k v tail) :
    ∃ t ev, MacPath base j s (request (macKind j) (s.reg 6) k v tail) ev t := by
  have front := h.launch pc
  exact mac_path front (h.environment front) req h.clear

theorem SignerContext.after_mac (h : SignerContext base s)
    (p : MacPath base j s c events t) : SignerContext base t := by
  have out := p.result
  have same := out.effect.stable h.scalar.data.shape.space (by decide)
  apply h.transfer _ out.stack same
  rw [out.stack,out.pool]
  exact h.scalar.transfer same (h.scalar.point.mul.window.keep p.grants)

theorem SignerContext.after_draw {d e z} (h : SignerContext base s)
    (p : DrawPath base s d e z events t) : SignerContext base t := by
  have out := p.result
  exact h.transfer out.context out.stack out.stable

end Crypto.Secp256k1.Sign.RISCV64
