import Proofs.Secp256k1Sign.RISCVWhole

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
open Crypto.Secp256k1.PublicKey (orderWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.RISCV64 (Access)

structure SeedRead (base : BitVec 64) (s : CPU) : Prop where
  context : SignerContext base s
  key : ClearOfLocals (s.reg 9) (s.reg 2)
  hash : ClearOfLocals (s.reg 18) (s.reg 2)
  keyRead : ∀ i < 32, s.mem.canRead (s.reg 9 + BitVec.ofNat 64 i) 1 = true
  hashRead : ∀ i < 32, s.mem.canRead (s.reg 18 + BitVec.ofNat 64 i) 1 = true

variable {base } {s : CPU}

theorem SeedRead.store (_h : SeedRead base s) :
    Staged 424 2 2 s (privateState s) :=
  store_effect 424 2 2 s

theorem SeedRead.order (h : SeedRead base s) :
    readLimbs (privateState s).mem (s.reg 25) = orderWords := by
  have c := h.context.scalar
  have orig : readLimbs s.mem (s.reg 25) = orderWords := by
    apply Crypto.P256.PointLoad.words_value_injective
    rw [PublicKey.orderWords_value]
    exact c.data.literal.modulus
  rw [← orig]
  have data := store_limbs h.store.memory
  have slot := c.data.shape.space.slot 424 32 (by decide)
  apply same_limbs
  intro j
  have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ c.data.shape.valid j.val
    (by change j.val < 104; omega)
  exact data.outside _ (Crypto.ARM64.Imported.caller_outside_delta _ slot.1 _
    (fun hit => c.data.shape.away _ ⟨slot.2 _ hit,inside⟩))

theorem SeedRead.digest (h : SeedRead base s) : DigestReady (privateState s) := by
  have ptr : (privateState s).reg 25 = s.reg 25 := by rw [CPU.reg,h.store.saved];rfl
  constructor
  rw [ptr]; exact h.order

theorem SeedRead.inputs (h : SeedRead base s) : SeedInputs s :=
  ⟨h.key,h.hash,h.digest⟩

end Crypto.Secp256k1.Sign.RISCV64
