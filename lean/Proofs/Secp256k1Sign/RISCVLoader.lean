import Proofs.Secp256k1Sign.RISCVAfterTest

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance loop reference tested framed expected
open Crypto.RISCV64 (Access)

def localBase (s : CPU) := s.reg 2 - 1120#64

/-- Loading and read/write grants are independent of the values in the private save area.
    The loader describes only the memory, with fixed stack and literal addresses. -/
def SameImage (s t : CPU) : Prop :=
  ∀ q, 104 ≤ (q - (s.reg 2 - 112#64)).toNat → t.mem.cells q = s.mem.cells q

structure Loader (base : BitVec 64) (s : CPU) : Prop where
  scalar : ∀ t, SameImage s t → ScalarContext base (localBase s) (primePool base + 104#64) t
  mac : ∀ t, SameImage s t → MacImages (base + destination .mac) (localBase s) t
  literals : SourceTable s.mem (primePool base)
  permitted : SourceReads s.mem (primePool base)
  protect : ∀ j, j < 272 → ¬ (frame s).Contains (primePool base + BitVec.ofNat 64 j)
  apart : TableApart (localBase s) (primePool base)
  literal : readLimbs s.mem (base + 0x25f8#64) = halfOrder
  keepHalf : ∀ j, j < 32 → ¬ (frame s).Contains (base + 0x25f8#64 + BitVec.ofNat 64 j)
  half : ClearRange (localBase s) 992 (base + 0x25f8#64) 32
  readHalf : Readable s.mem (base + 0x25f8#64)

variable {base } {s t : CPU}

theorem Front.image (h : Front base s) : SameImage s (tested s) := by
  intro q hq
  rw [(decision h.entry).memory]
  rw [framed,(save_effect s).2.2]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 13 q hq

theorem Loader.context (l : Loader base s) (h : Front base s) :
    SignerContext base (tested s) := by
  refine ⟨?_,?_,h.code.tableAligned⟩
  · rw [(decision h.entry).stack,h.entry.pool]
    exact l.scalar _ h.image
  · rw [(decision h.entry).stack]
    exact l.mac _ h.image

theorem Loader.table (l : Loader base s) (h : Front base s) :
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

theorem Loader.grants (l : Loader base s) (h : Front base s) :
    SourceReads (tested s).mem (primePool base) := by
  have p : PreservesAccess s (tested s) := fun a h₀ => h.replay.keeps_access a h₀
  exact ⟨p.readable l.permitted.square,p.readable l.permitted.x,
    p.readable l.permitted.y,p.readable l.permitted.z⟩

end Crypto.Secp256k1.Sign.RISCV64
