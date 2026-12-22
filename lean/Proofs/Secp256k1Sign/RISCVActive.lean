import Proofs.Secp256k1Sign.RISCVMacBridge
import Proofs.Secp256k1Sign.RISCVControlReplay
import Proofs.Secp256k1Sign.MacSeed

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
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject

structure Active (base : BitVec 64) (s : CPU) (d e : Fn) : Prop where
  context : SignerContext base s
  frame : SigningFrame s.mem (s.reg 2) d.val e.val

structure Held (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19

variable {base j c events d e} {s t u : CPU}

theorem Held.refl (s : CPU) : Held s s := ⟨rfl,rfl,rfl⟩

theorem Held.then_run (h : Held s t) (g : Held t u) : Held s u :=
  ⟨g.stack.trans h.stack,g.pool.trans h.pool,g.output.trans h.output⟩

theorem MacPath.held (p : MacPath base j s c events t) : Held s t :=
  ⟨p.result.stack,p.result.pool,p.result.output⟩

theorem Active.after_mac (h : Active base s d e) (p : MacPath base j s c events t) :
    Active base t d e :=
  ⟨h.context.after_mac p,p.retain h.context.scalar.data.shape.space.upper h.frame⟩

theorem Active.after_draw {z} (h : Active base s d e) (p : DrawPath base s d e z events t) :
    Active base t d e :=
  ⟨h.context.after_draw p,p.result.frame⟩

theorem DrawPath.held {z} (p : DrawPath base s d e z events t) : Held s t :=
  ⟨p.result.stack,p.result.pool,p.result.output⟩

theorem ControlFrame.held (f : ControlFrame s t) : Held s t :=
  ⟨f.stack,
    f.saved 25 (by decide) (by decide) (by decide) (by decide),
    f.saved 19 (by decide) (by decide) (by decide) (by decide)⟩

theorem Active.control (h : Active base s d e) (f : ControlFrame s t)
    (_path : Crypto.RISCV64.Linked.Replay (program base) s events t) :
    Active base t d e := by
  have held := f.held
  have same : Stable s.mem t.mem (s.reg 2) 992 := by
    rw [f.memory]
    exact Stable.refl _ _ _
  refine ⟨?_,?_⟩
  · apply h.context.transfer _ held.stack same
    rw [held.stack,held.pool]
    apply h.context.scalar.transfer same
    rw [f.memory]
    exact h.context.scalar.point.mul.window
  · rw [held.stack,f.memory]
    exact h.frame

theorem Active.mac_pair {d₂ e₂ k v tail k₂ v₂ tail₂}
    (h : Active base s d e) (g : Active base t d₂ e₂)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j))
    (pc' : t.pc = base + BitVec.ofNat 64 (setupOffset j))
    (one : RequestReady (macKind j) s.mem (s.reg 2) (s.reg 6) (s.reg 5) k v tail)
    (two : RequestReady (macKind j) t.mem (t.reg 2) (t.reg 6) (t.reg 5) k₂ v₂ tail₂)
    (sz : tail.size = tail₂.size) (stack : s.reg 2 = t.reg 2) :
    ∃ u w ev, MacPath base j s (request (macKind j) (s.reg 6) k v tail) ev u ∧
      MacPath base j t (request (macKind j) (t.reg 6) k₂ v₂ tail₂) ev w := by
  obtain ⟨u,xs,p⟩ := h.context.invoke pc one
  obtain ⟨w,ys,q⟩ := g.context.invoke pc' two
  rw [p.public q stack (one.public two sz)] at p
  exact ⟨u,w,ys,p,q⟩

end Crypto.Secp256k1.Sign.RISCV64
