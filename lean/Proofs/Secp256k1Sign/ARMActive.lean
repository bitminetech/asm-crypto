import Proofs.Secp256k1Sign.ARMMacBridge
import Proofs.Secp256k1Sign.ARMControlReplay
import Proofs.Secp256k1Sign.MacSeed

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
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject

structure Active (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) (d e : Fn) : Prop where
  context : SignerContext fast os base a s
  frame : SigningFrame s.mem (s.sp) d.val e.val
  live : s.status = .Running

structure Held (s t : State) : Prop where
  stack : t.sp = s.sp
  pool : t.readReg64 .x26 = s.readReg64 .x26
  output : t.readReg64 .x21 = s.readReg64 .x21
  platform : t.readReg64 .x18 = s.readReg64 .x18

variable {fast os base a fpcr j c events d e} {s t u : State}

theorem Held.refl (s : State) : Held s s := ⟨rfl,rfl,rfl,rfl⟩

theorem Held.then_run (h : Held s t) (g : Held t u) : Held s u :=
  ⟨g.stack.trans h.stack,g.pool.trans h.pool,g.output.trans h.output,g.platform.trans h.platform⟩

theorem MacPath.held (p : MacPath fast os base a fpcr j s c events t) : Held s t :=
  ⟨p.result.stack,p.result.pool,p.result.output,p.result.platform⟩

theorem Active.after_mac (h : Active fast os base a s d e) (p : MacPath fast os base a fpcr j s c events t) :
    Active fast os base a t d e :=
  ⟨h.context.after_mac p,p.retain h.context.scalar.data.shape.space.upper h.frame,p.result.live⟩

theorem Active.after_draw {z} (h : Active fast os base a s d e) (p : DrawPath os base s d e z events t) :
    Active fast os base a t d e :=
  ⟨h.context.after_draw p,p.result.frame,p.result.live⟩

theorem DrawPath.held {z} (p : DrawPath os base s d e z events t) : Held s t :=
  ⟨p.result.stack,p.result.pool,p.result.output,p.result.platform⟩

theorem ControlFrame.held (f : ControlFrame s t) : Held s t :=
  ⟨f.stack,
    f.saved 26 (by decide) (by decide) (by decide) (by decide),
    f.saved 21 (by decide) (by decide) (by decide) (by decide),
    f.saved 18 (by decide) (by decide) (by decide) (by decide)⟩

theorem Active.control (h : Active fast os base a s d e) (f : ControlFrame s t)
    (_path : Crypto.ARM64.Linked.LinkedExecution (program os base) s events t) :
    Active fast os base a t d e := by
  have held := f.held
  have same : Stable s.mem t.mem (s.sp) 928 := by
    rw [f.memory]
    exact Stable.refl _ _ _
  refine ⟨?_,?_,f.live.trans h.live⟩
  · apply h.context.transfer _ held.stack same
    rw [held.stack,held.pool]
    apply h.context.scalar.transfer same
    rw [f.memory]
    exact h.context.scalar.point.mul.window
  · rw [held.stack,f.memory]
    exact h.frame

theorem Active.mac_pair (fpcr fp₂ : BitVec 32) {other d₂ e₂ k v tail k₂ v₂ tail₂}
    (h : Active fast os base a s d e) (g : Active fast os base other t d₂ e₂)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j))
    (pc' : t.pc = base + BitVec.ofNat 64 (setupOffset j))
    (one : RequestReady (macKind j) s.mem (s.sp) (s.readReg64 .x10) (s.readReg64 .x9) k v tail)
    (two : RequestReady (macKind j) t.mem (t.sp) (t.readReg64 .x10) (t.readReg64 .x9) k₂ v₂ tail₂)
    (sz : tail.size = tail₂.size) (stack : s.sp = t.sp) :
    ∃ u w ev, MacPath fast os base a fpcr j s (request (macKind j) (s.readReg64 .x10) k v tail) ev u ∧
      MacPath fast os base other fp₂ j t (request (macKind j) (t.readReg64 .x10) k₂ v₂ tail₂) ev w := by
  obtain ⟨u,xs,p⟩ := h.context.invoke fpcr h.live pc one
  obtain ⟨w,ys,q⟩ := g.context.invoke fp₂ g.live pc' two
  rw [p.public q stack (one.public two sz)] at p
  exact ⟨u,w,ys,p,q⟩

end Crypto.Secp256k1.Sign.ARM64
