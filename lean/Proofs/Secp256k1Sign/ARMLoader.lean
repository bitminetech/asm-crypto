import Proofs.Secp256k1Sign.ARMAfterTest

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

def localBase (s : State) := s.sp - 1104#64

/-- Loading and read/write grants are independent of the values in the private save area.
    The loader describes only the memory, with fixed stack and literal addresses. -/
def SameImage (s t : State) : Prop :=
  ∀ q, 96 ≤ (q - (s.sp - 96#64)).toNat → t.mem.cells q = s.mem.cells q

structure Loader (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) : Prop where
  scalar : ∀ t, SameImage s t → ScalarContext os base (localBase s) (primePool base + 104#64) t
  mac : ∀ t, SameImage s t → MacImages fast (macSystem os) (base + destination os .mac) (localBase s) t a
  literals : SourceTable s.mem (primePool base)
  permitted : SourceReads s.mem (primePool base)
  protect : ∀ j, j < 272 → ¬ (frame s).Contains (primePool base + BitVec.ofNat 64 j)
  apart : TableApart (localBase s) (primePool base)

variable {fast os base a } {s t : State}

theorem Front.image (h : Front fast os base a s) : SameImage s (tested s) := by
  intro q hq
  rw [(decision h.entry).memory]
  rw [(framed_effect h.entry).memory,Crypto.HMACSHA256.ARM64.frameMem]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 q hq

theorem Loader.context (l : Loader fast os base a s) (h : Front fast os base a s) :
    SignerContext fast os base a (tested s) := by
  refine ⟨?_,?_⟩
  · rw [(decision h.entry).stack,h.entry.pool]
    exact l.scalar _ h.image
  · rw [(decision h.entry).stack]
    exact l.mac _ h.image

theorem Loader.table (l : Loader fast os base a s) (h : Front fast os base a s) :
    SourceTable (tested s).mem (primePool base) := by
  have eq (off : Nat) (fit : off + 32 ≤ 272) :
      readLimbs (tested s).mem (primePool base + BitVec.ofNat 64 off) =
        readLimbs s.mem (primePool base + BitVec.ofNat 64 off) := by
    apply same_limbs
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.entry.outside _ (l.protect _ (by omega))
  exact ⟨(congrArg Words.value (eq 176 (by decide))).trans l.literals.square,
    (congrArg Words.value (eq 208 (by decide))).trans l.literals.x,
    (congrArg Words.value (eq 240 (by decide))).trans l.literals.y,
    (congrArg Words.value (eq 40 (by decide))).trans l.literals.z⟩

theorem Loader.grants (l : Loader fast os base a s) (h : Front fast os base a s) :
    SourceReads (tested s).mem (primePool base) := by
  have p := linked_grants h.replay
  exact ⟨fun i => p.read _ _ (l.permitted.square i),fun i => p.read _ _ (l.permitted.x i),
    fun i => p.read _ _ (l.permitted.y i),fun i => p.read _ _ (l.permitted.z i)⟩

end Crypto.Secp256k1.Sign.ARM64
