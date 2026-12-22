import Proofs.Secp256k1Sign.X86AfterTest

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
attribute [local irreducible] runOps parentTrace advance loop reference tested framed expected

def localBase (s : Cpu) := s.regs.get .rsp - 1064#64

/-- Loading and read/write grants are independent of the values in the private save area.
    The loader describes only the memory, with fixed stack and literal addresses. -/
def SameImage (s t : Cpu) : Prop :=
  ∀ q, 48 ≤ (q - (s.regs.get .rsp - 48#64)).toNat → (byteView t.mem).cells q = (byteView s.mem).cells q

structure Loader (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  scalar : ∀ t, SameImage s t → ScalarContext os base a (localBase s) (primePool base + 104#64) t
  mac : ∀ t, SameImage s t → MacImages fast (macSystem os) (base + destination os .mac) (localBase s) t a
  literals : SourceTable (byteView s.mem) (primePool base)
  permitted : SourceReads a (primePool base)
  protect : ∀ j, j < 272 → ¬ (frame s).Contains (primePool base + BitVec.ofNat 64 j)
  apart : TableApart (localBase s) (primePool base)
  direction : s.flags.df = false
  hmac : canonical (base + destination os .mac) = true
  link : ∀ j, canonical (base + BitVec.ofNat 64 (site (macSite j)) + 5#64) = true
  target : canonical (base + 0x784#64) = true
  exitTarget : canonical (base + 0x7b6#64) = true
  retry : canonical (base + 0x3ab#64) = true

variable {fast os base a } {s t : Cpu}

theorem Front.image (h : Front fast os base a s) : SameImage s (tested s) := by
  intro q hq
  rw [(decision h.entry).memory]
  have f : (framed s).mem.read q = s.mem.read q := by
    rw [(framed_effect s h.entry.live).memory,← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
    exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s q hq
  simp only [byteView,Arm64.Memory.ofFn,f]

theorem Loader.context (l : Loader fast os base a s) (h : Front fast os base a s) :
    SignerContext fast os base a (tested s) := by
  refine ⟨?_,?_,?_,l.hmac,l.link,l.target⟩
  · rw [(decision h.entry).stack,h.entry.pool]
    exact l.scalar _ h.image
  · rw [(decision h.entry).stack]
    exact l.mac _ h.image
  · exact (congrArg (fun z => z.2.2.2.2.2) h.replay.keeps_platform).trans l.direction

theorem Loader.table (l : Loader fast os base a s) (h : Front fast os base a s) :
    SourceTable (byteView (tested s).mem) (primePool base) := by
  have eq (off : Nat) (fit : off + 32 ≤ 272) :
      readLimbs (byteView (tested s).mem) (primePool base + BitVec.ofNat 64 off) =
        readLimbs (byteView s.mem) (primePool base + BitVec.ofNat 64 off) := by
    apply same_limbs
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.entry.outside _ (l.protect _ (by omega))
  exact ⟨(congrArg Words.value (eq 176 (by decide))).trans l.literals.square,
    (congrArg Words.value (eq 208 (by decide))).trans l.literals.x,
    (congrArg Words.value (eq 240 (by decide))).trans l.literals.y,
    (congrArg Words.value (eq 40 (by decide))).trans l.literals.z⟩

theorem Loader.grants (l : Loader fast os base a s) (_h : Front fast os base a s) :
    SourceReads a (primePool base) := by
  exact l.permitted

end Crypto.Secp256k1.Sign.X86_64
