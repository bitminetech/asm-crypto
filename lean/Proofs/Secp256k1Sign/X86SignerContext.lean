import Proofs.Secp256k1Sign.X86DrawPath
import Proofs.Secp256k1Sign.X86MacImages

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

structure SignerContext (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  scalar : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s
  mac : MacImages fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) s a
  direction : s.flags.df = false
  hmac : canonical (base + destination os .mac) = true
  link : ∀ j, canonical (base + BitVec.ofNat 64 (site (macSite j)) + 5#64) = true
  target : canonical (base + 0x784#64) = true

variable {fast os base a j} {s t : Cpu}

theorem SignerContext.transfer (h : SignerContext fast os base a s)
    (scalar : ScalarContext os base a (t.regs.get .rsp) (t.regs.get .r15) t) (stack : t.regs.get .rsp = s.regs.get .rsp)
    (same : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920) (df : t.flags.df = false) :
    SignerContext fast os base a t := by
  refine ⟨scalar,?_,df,h.hmac,h.link,h.target⟩
  rw [stack]
  exact h.mac.transfer same

theorem SignerContext.writes (h : SignerContext fast os base a s) : MacWrites a s := by
  have w := h.scalar.point.mul.window
  have sep := (w.permit (w.toSpace.slot 120 1 (by decide))).2
  have len := (w.permit (w.toSpace.slot 80 8 (by decide))).2
  have cap := (w.permit (w.toSpace.slot 192 8 (by decide))).2
  constructor
  · simpa only [BitVec.add_zero] using Crypto.P256.PointLoad.X86_64.permits_write sep 0 1 (Nat.le_refl 1)
  · simpa only [BitVec.add_zero] using Crypto.P256.PointLoad.X86_64.permits_write len 0 8 (Nat.le_refl 8)
  · simpa only [BitVec.add_zero] using Crypto.P256.PointLoad.X86_64.permits_write cap 0 8 (Nat.le_refl 8)

theorem SignerContext.launch (h : SignerContext fast os base a s)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (setupOffset j)) :
    LaunchAccess os base a j s := by
  refine ⟨pc,h.writes,h.scalar.point.code,live,h.hmac,?_⟩
  intro p byte
  obtain ⟨k,hk,rfl⟩ := byte
  have fit := h.scalar.data.shape.space.stack 0 8 (by decide)
  rw [Space.link_slot] at fit
  exact h.scalar.point.mul.window.output _ (fit.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ fit.1 k hk))

theorem SignerContext.entry_stable (h : SignerContext fast os base a s) (front : LaunchAccess os base a j s) :
    Stable (byteView s.mem) (byteView (macEntry os j s).mem) (s.regs.get .rsp) 920 := by
  rw [front.called.memory,Crypto.X86_64.byteView_write64,front.setup.stack,front.setup.memory]
  exact (stable_header h.scalar.data.shape.space _ _ _).trans (Stable.push h.scalar.data.shape.space (by decide) _)

theorem SignerContext.clear (h : SignerContext fast os base a s) :
    MacClear (s.regs.get .rsp) base (Crypto.Keccak256.byteLength (SignImage.X86_64.instructions os)) := by
  intro i hi hp
  have r := h.scalar.point.code.rights
  exact r.separate _ (r.code i hi).2
    (h.scalar.point.mul.window.output _ (h.scalar.data.shape.space.mac (by decide) _ hp)).2

end Crypto.Secp256k1.Sign.X86_64
