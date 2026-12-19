import Proofs.Secp256k1Sign.ARMWhole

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
open Crypto.Secp256k1.PublicKey (orderWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

structure SeedRead (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) : Prop where
  context : SignerContext fast os base a s
  key : ClearOfLocals (s.readReg64 .x19) (s.sp)
  hash : ClearOfLocals (s.readReg64 .x20) (s.sp)
  live : s.status = .Running
  keyRead : Reads s.mem (s.readReg64 .x19)
  hashRead : Reads s.mem (s.readReg64 .x20)

variable {fast os base a } {s : State}

theorem SeedRead.store (h : SeedRead fast os base a s) :
    Staged 424 s (privateState s) :=
  store_effect 424 s (h.context.scalar.write_slot 424 (by decide))

theorem SeedRead.order (h : SeedRead fast os base a s) :
    readLimbs (privateState s).mem (s.readReg64 .x26) = orderWords := by
  have c := h.context.scalar
  have orig : readLimbs s.mem (s.readReg64 .x26) = orderWords := by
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
  have ptr : loadAt (privateState s) = loadAt s := h.store.saved 26 (by decide)
  have hash : (privateState s).readReg64 .x20 = s.readReg64 .x20 := h.store.saved 20 (by decide)
  refine ⟨⟨h.store.live.trans h.live,?_,?_⟩,?_⟩
  · rw [ptr,h.store.memory]
    intro j
    exact writeWords_canRead _ _ _ _ _ _ (h.context.scalar.read_pool j)
  · rw [ptr]; exact h.order
  · rw [hash,h.store.memory]
    intro j
    exact writeWords_canRead _ _ _ _ _ _ (h.hashRead j)

theorem SeedRead.reduced (h : SeedRead fast os base a s) :
    WriteBlock (privateState s).mem (s.sp + 456#64) := by
  rw [h.store.memory]
  obtain ⟨a,b,c,d⟩ := h.context.scalar.write_slot 456 (by decide)
  constructor <;> simp only [writeWords_canWrite] <;> assumption

theorem SeedRead.prepared (h : SeedRead fast os base a s) :
    ScalarsPrepared s (scalarState s) := by
  apply scalar_setup_effect (h.context.scalar.write_slot 424 (by decide)) h.reduced h.digest
  intro j
  have := h.hash j
  bv_omega

end Crypto.Secp256k1.Sign.ARM64
