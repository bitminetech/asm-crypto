import Proofs.Secp256k1Sign.X86MacBridge
import Proofs.Secp256k1Sign.X86ControlReplay
import Proofs.Secp256k1Sign.MacSeed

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
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject

structure Active (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) : Prop where
  context : SignerContext fast os base a s
  frame : SigningFrame (byteView s.mem) (s.regs.get .rsp) d.val e.val
  live : s.ms = none
  retry : canonical (base + 0x3ab#64) = true
  exitTarget : canonical (base + 0x7b6#64) = true

structure Held (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .r14 = s.regs.get .r14

variable {fast os base a j c events d e} {s t u : Cpu}

theorem Held.refl (s : Cpu) : Held s s := ⟨rfl,rfl,rfl⟩

theorem Held.then_run (h : Held s t) (g : Held t u) : Held s u :=
  ⟨g.stack.trans h.stack,g.pool.trans h.pool,g.output.trans h.output⟩

theorem MacPath.held (p : MacPath fast os base a j s c events t) : Held s t :=
  ⟨p.result.stack,p.result.pool,p.result.output⟩

theorem Active.after_mac (h : Active fast os base a s d e) (p : MacPath fast os base a j s c events t) :
    Active fast os base a t d e :=
  ⟨h.context.after_mac p,p.retain h.context.scalar.data.shape.space.upper h.frame,p.result.live,h.retry,h.exitTarget⟩

theorem Active.after_draw {z} (h : Active fast os base a s d e) (p : DrawPath os base a s d e z events t) :
    Active fast os base a t d e :=
  ⟨h.context.after_draw p,p.result.frame,p.result.live,h.retry,h.exitTarget⟩

theorem DrawPath.held {z} (p : DrawPath os base a s d e z events t) : Held s t :=
  ⟨p.result.stack,p.result.pool,p.result.output⟩

theorem ControlFrame.held (f : ControlFrame s t) : Held s t :=
  ⟨f.saved .rsp (by decide) (by decide) (by decide) (by decide),
    f.saved .r15 (by decide) (by decide) (by decide) (by decide),
    f.saved .r14 (by decide) (by decide) (by decide) (by decide)⟩

theorem Active.control (h : Active fast os base a s d e) (f : ControlFrame s t)
    (path : Crypto.X86_64.Linked.LinkedReplay (family os base) a s events t) :
    Active fast os base a t d e := by
  have held := f.held
  have same : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 := by
    rw [f.memory]
    exact Stable.refl _ _ _
  refine ⟨?_,?_,f.live,h.retry,h.exitTarget⟩
  · apply h.context.transfer _ held.stack same ((congrArg (fun z => z.2.2.2.2.2) path.keeps_platform).trans h.context.direction)
    rw [held.stack,held.pool]
    apply h.context.scalar.transfer same
  · rw [held.stack,f.memory]
    exact h.frame

theorem Active.mac_pair {other d₂ e₂ k v tail k₂ v₂ tail₂}
    (h : Active fast os base a s d e) (g : Active fast os base other t d₂ e₂)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset j))
    (pc' : t.rip = base + BitVec.ofNat 64 (setupOffset j))
    (one : RequestReady (macKind j) (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx) (s.regs.get .rdx) k v tail)
    (two : RequestReady (macKind j) (byteView t.mem) (t.regs.get .rsp) (t.regs.get .rbx) (t.regs.get .rdx) k₂ v₂ tail₂)
    (sz : tail.size = tail₂.size) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u w ev, MacPath fast os base a j s (request (macKind j) (s.regs.get .rbx) k v tail) ev u ∧
      MacPath fast os base other j t (request (macKind j) (t.regs.get .rbx) k₂ v₂ tail₂) ev w := by
  obtain ⟨u,xs,p⟩ := h.context.invoke h.live pc one
  obtain ⟨w,ys,q⟩ := g.context.invoke g.live pc' two
  rw [p.public q stack (one.public two sz)] at p
  exact ⟨u,w,ys,p,q⟩

end Crypto.Secp256k1.Sign.X86_64
