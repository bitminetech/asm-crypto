import Proofs.Secp256k1Sign.ARMBody
import Proofs.Secp256k1Sign.ARMInitReplay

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
attribute [local irreducible] runDecoded decodedEvents advance loop reference
open EthLib.Base.ByteOrder (ofBE)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.PointLoad.ARM64 (limbs)

structure StartUp (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) (d e : Fn) (key hash : Vector UInt8 32) : Prop where
  context : SignerContext fast os base a s
  inputs : SigningInputs key hash d e
  scalar : (limbs s).value = d.val
  keyBytes : digestAt s.mem (s.readReg64 .x19) = key
  hashBytes : digestAt s.mem (s.readReg64 .x20) = hash
  seed : SeedInputs s
  pc : s.pc = base + 124#64
  pool : (s.readReg64 .x26) = primePool base + 104#64
  apart : TableApart (s.sp) (primePool base)
  table : SourceTable s.mem (primePool base)
  access : ConstantAccess (materialState s)
  live : s.status = .Running

variable {fast os base a fpcr d e key hash z} {s t u : State}

theorem StartUp.replay (h : StartUp fast os base a s d e key hash) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (initialEvents s) (initialState s) :=
  initial_replay h.seed h.pc h.context.scalar.point.code h.live h.access h.pool h.apart h.table

theorem StartUp.effect (h : StartUp fast os base a s d e key hash) : Initialized base s (initialState s) :=
  initialize_signer h.seed h.pc h.pool h.apart h.table h.access

theorem StartUp.stable (h : StartUp fast os base a s d e key hash) :
    Stable s.mem (initialState s).mem (s.sp) 928 := by
  intro p hp
  have space := h.context.scalar.data.shape.space
  rw [space.work_eq] at hp
  apply h.effect.outside
  have := space.upper
  bv_omega

theorem StartUp.held (h : StartUp fast os base a s d e key hash) : Held s (initialState s) :=
  ⟨h.effect.stack,h.effect.pool,h.effect.output,h.effect.platform⟩

theorem StartUp.next (h : StartUp fast os base a s d e key hash) :
    SignerContext fast os base a (initialState s) := by
  apply h.context.transfer _ h.held.stack h.stable
  rw [h.held.stack,h.held.pool]
  exact h.context.scalar.transfer h.stable (h.context.scalar.point.mul.window.keep (linked_grants h.replay))

theorem StartUp.seeded (h : StartUp fast os base a s d e key hash) :
    SeedStart fast os base a (initialState s) d e (seedMaterial key hash) := by
  have f := h.effect
  refine ⟨⟨h.next,?_,f.live⟩,f.pc,?_,seed_size _ _,?_⟩
  · rw [f.stack,← h.scalar,h.inputs.digest,← h.hashBytes]
    exact f.frame
  · rw [f.stack,← h.keyBytes,← h.hashBytes]
    exact f.nonce
  · rw [f.stack]; exact f.zero

theorem initial_cost (s : State) : (initialEvents s).length ≤ 2048 := by
  simp only [initialEvents,List.length_append,Crypto.HMACSHA256.ARM64.decodedEvents_length]
  decide +kernel

inductive MiddlePath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) (d e : Fn) (key hash : Vector UInt8 32) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {t first last}
      (init : Crypto.ARM64.Linked.LinkedExecution (program os base) s first (initialState s))
      (body : BodyPath fast os base a fpcr (initialState s) d e key hash last t) (limit : first.length ≤ 2048) :
    MiddlePath fast os base a fpcr s d e key hash (first ++ last) t

theorem StartUp.middle_pair (fpcr fp₂ : BitVec 32) {other d₂ e₂ key₂ hash₂}
    (h : StartUp fast os base a s d e key hash) (g : StartUp fast os base other t d₂ e₂ key₂ hash₂)
    (same : SetupPair s t) :
    ∃ u w ev z z₂, MiddlePath fast os base a fpcr s d e key hash ev u ∧ MiddlePath fast os base other fp₂ t d₂ e₂ key₂ hash₂ ev w ∧
      BodyResult fast os base a s u d e key hash z ∧ BodyResult fast os base other t w d₂ e₂ key₂ hash₂ z₂ := by
  obtain ⟨u,w,_,z,z₂,p,q,l,k⟩ := h.seeded.body_pair fpcr fp₂ g.seeded h.inputs g.inputs
    (h.held.stack.trans (same.stack.trans g.held.stack.symm))
    (h.held.pool.trans (same.pool.trans g.held.pool.symm))
  have first := h.replay
  rw [initial_public same h.seed g.seed h.access g.access] at first
  exact ⟨_,_,_,z,z₂,.run first p (initial_cost t),.run g.replay q (initial_cost t),⟨l.result.before h.held h.stable,l.exactResult⟩,
    k.result.before g.held g.stable,k.exactResult⟩

end Crypto.Secp256k1.Sign.ARM64
