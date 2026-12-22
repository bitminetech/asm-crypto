import Proofs.Secp256k1Sign.X86Body
import Proofs.Secp256k1Sign.X86InitReplay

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
attribute [local irreducible] runOps parentTrace advance loop reference
open EthLib.Base.ByteOrder (ofBE)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.PointLoad.X86_64 (limbs)

structure StartUp (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (key hash : Vector UInt8 32) : Prop where
  context : SignerContext fast os base a s
  inputs : SigningInputs key hash d e
  scalar : (limbs s).value = d.val
  keyBytes : digestAt (byteView s.mem) (s.regs.get .r12) = key
  hashBytes : digestAt (byteView s.mem) (s.regs.get .rsi) = hash
  seed : SeedInputs s
  pc : s.rip = base + 117#64
  pool : (s.regs.get .r15) = primePool base + 104#64
  apart : TableApart (s.regs.get .rsp) (primePool base)
  table : SourceTable (byteView s.mem) (primePool base)
  grants : InitialGrants a s
  retry : canonical (base + 0x3ab#64) = true
  exitTarget : canonical (base + 0x7b6#64) = true

variable {fast os base a d e key hash z} {s t u : Cpu}

theorem StartUp.replay (h : StartUp fast os base a s d e key hash) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (initialEvents s) (initialState s) :=
  initial_replay h.seed h.pc h.context.scalar.point.code h.grants h.pool h.apart h.table

theorem StartUp.effect (h : StartUp fast os base a s d e key hash) : Initialized base s (initialState s) :=
  initialize_signer h.seed h.pc h.pool h.apart h.table

theorem StartUp.stable (h : StartUp fast os base a s d e key hash) :
    Stable (byteView s.mem) (byteView (initialState s).mem) (s.regs.get .rsp) 920 := by
  intro p hp
  have space := h.context.scalar.data.shape.space
  rw [space.work_eq] at hp
  apply h.effect.outside
  have := space.upper
  bv_omega

theorem StartUp.held (h : StartUp fast os base a s d e key hash) : Held s (initialState s) :=
  ⟨h.effect.stack,h.effect.pool,h.effect.output⟩

theorem StartUp.next (h : StartUp fast os base a s d e key hash) :
    SignerContext fast os base a (initialState s) := by
  apply h.context.transfer _ h.held.stack h.stable ((congrArg (fun z => z.2.2.2.2.2) h.replay.keeps_platform).trans h.context.direction)
  rw [h.held.stack,h.held.pool]
  exact h.context.scalar.transfer h.stable

theorem StartUp.seeded (h : StartUp fast os base a s d e key hash) :
    SeedStart fast os base a (initialState s) d e (seedMaterial key hash) := by
  have f := h.effect
  refine ⟨⟨h.next,?_,f.live,h.retry,h.exitTarget⟩,f.pc,?_,seed_size _ _,?_⟩
  · rw [f.stack,← h.scalar,h.inputs.digest,← h.hashBytes]
    exact f.frame
  · rw [f.stack,← h.keyBytes,← h.hashBytes]
    exact f.nonce
  · rw [f.stack]; exact f.zero

theorem initial_cost (s : Cpu) : (initialEvents s).length ≤ 2048 := by
  simp only [initialEvents,List.length_append,ECDH.X86_64.parent_trace_length]
  decide +kernel

inductive MiddlePath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (key hash : Vector UInt8 32) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {t first last}
      (init : Crypto.X86_64.Linked.LinkedReplay (family os base) a s first (initialState s))
      (body : BodyPath fast os base a (initialState s) d e key hash last t) (limit : first.length ≤ 2048) :
    MiddlePath fast os base a s d e key hash (first ++ last) t

theorem StartUp.middle_pair {other d₂ e₂ key₂ hash₂}
    (h : StartUp fast os base a s d e key hash) (g : StartUp fast os base other t d₂ e₂ key₂ hash₂)
    (same : SetupPair s t) :
    ∃ u w ev z z₂, MiddlePath fast os base a s d e key hash ev u ∧ MiddlePath fast os base other t d₂ e₂ key₂ hash₂ ev w ∧
      BodyResult fast os base a s u d e key hash z ∧ BodyResult fast os base other t w d₂ e₂ key₂ hash₂ z₂ := by
  obtain ⟨u,w,_,z,z₂,p,q,l,k⟩ := h.seeded.body_pair g.seeded h.inputs g.inputs
    (h.held.stack.trans (same.stack.trans g.held.stack.symm))
    (h.held.pool.trans (same.pool.trans g.held.pool.symm))
  have first := h.replay
  rw [initial_public same h.seed g.seed] at first
  exact ⟨_,_,_,z,z₂,.run first p (initial_cost t),.run g.replay q (initial_cost t),⟨l.result.before h.held h.stable,l.exactResult⟩,
    k.result.before g.held g.stable,k.exactResult⟩

end Crypto.Secp256k1.Sign.X86_64
