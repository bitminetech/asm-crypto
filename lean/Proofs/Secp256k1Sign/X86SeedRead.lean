import Proofs.Secp256k1Sign.X86Whole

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
open Crypto.Secp256k1.PublicKey (orderWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

structure SeedRead (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  context : SignerContext fast os base a s
  key : ClearOfLocals (s.regs.get .r12) (s.regs.get .rsp)
  hash : ClearOfLocals (s.regs.get .rsi) (s.regs.get .rsp)
  live : s.ms = none
  keyRead : Allowed a false (s.regs.get .r12)
  hashRead : Allowed a false (s.regs.get .rsi)

variable {fast os base a } {s : Cpu}

theorem SeedRead.store (h : SeedRead fast os base a s) :
    Staged 424 s (privateState s) :=
  store_effect 424 s h.live

theorem SeedRead.order (h : SeedRead fast os base a s) :
    readLimbs (byteView (privateState s).mem) (s.regs.get .r15) = orderWords := by
  have c := h.context.scalar
  have orig : readLimbs (byteView s.mem) (s.regs.get .r15) = orderWords := by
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

theorem SeedRead.digest (h : SeedRead fast os base a s) : DigestReady (privateState s) := by
  refine ⟨h.store.live,?_⟩
  unfold modulusWordsAt
  rw [h.store.saved]
  change Crypto.P256.ModMul.X86_64.readLimbs (privateState s).mem (s.regs.get .r15) = _
  rw [x86_limbs]
  exact h.order

theorem SeedRead.inputs (h : SeedRead fast os base a s) : SeedInputs s :=
  ⟨h.key,h.hash,h.digest,h.live⟩

end Crypto.Secp256k1.Sign.X86_64
