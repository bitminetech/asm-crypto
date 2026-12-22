import Proofs.Secp256k1Sign.RISCVBody
import Proofs.Secp256k1Sign.RISCVInitReplay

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
attribute [local irreducible] runOps observations advance loop reference
open EthLib.Base.ByteOrder (ofBE)
open Crypto.Kzg.FrFromDigest (digestAt)

structure StartUp (base : BitVec 64) (s : CPU) (d e : Fn) (key hash : Vector UInt8 32) : Prop where
  context : SignerContext base s
  inputs : SigningInputs key hash d e
  scalar : (scalarWords s).value = d.val
  keyBytes : digestAt s.mem (s.reg 9) = key
  hashBytes : digestAt s.mem (s.reg 18) = hash
  seed : SeedInputs s
  pc : s.pc = base + 460#64
  pool : (s.reg 25) = primePool base + 104#64
  apart : TableApart (s.reg 2) (primePool base)
  table : SourceTable s.mem (primePool base)
  grants : InitialGrants s

variable {base d e key hash z} {s t u : CPU}

theorem StartUp.bound (h : StartUp base s d e key hash) : BoundCode base s := by
  refine ⟨h.context.scalar.point.code,h.context.scalar.point.exec,?_,h.context.table⟩
  unfold frame
  rw [← Space.stack_zero]
  exact h.context.scalar.data.shape.space.aligned_stack 0 1120 (by decide) (by decide)

theorem StartUp.replay (h : StartUp base s d e key hash) :
    Crypto.RISCV64.Linked.Replay (program base) s (initialEvents s) (initialState s) :=
  initial_replay h.seed h.pc h.bound h.grants

theorem StartUp.effect (h : StartUp base s d e key hash) : Initialized base s (initialState s) :=
  initialize_signer h.seed h.pc h.pool h.apart h.table

theorem StartUp.stable (h : StartUp base s d e key hash) :
    Stable s.mem (initialState s).mem (s.reg 2) 992 := by
  intro p hp
  have space := h.context.scalar.data.shape.space
  rw [space.work_eq] at hp
  apply h.effect.outside
  have := space.upper
  bv_omega

theorem StartUp.held (h : StartUp base s d e key hash) : Held s (initialState s) :=
  ⟨h.effect.stack,h.effect.pool,h.effect.output⟩

theorem StartUp.next (h : StartUp base s d e key hash) :
    SignerContext base (initialState s) := by
  apply h.context.transfer _ h.held.stack h.stable
  rw [h.held.stack,h.held.pool]
  exact h.context.scalar.transfer h.stable (linked_window h.replay h.context.scalar.point.mul.window)

theorem StartUp.seeded (h : StartUp base s d e key hash) :
    SeedStart base (initialState s) d e (seedMaterial key hash) := by
  have f := h.effect
  refine ⟨⟨h.next,?_⟩,f.pc,?_,seed_size _ _⟩
  · rw [f.stack,← h.scalar,h.inputs.digest,← h.hashBytes]
    exact f.frame
  · rw [f.stack,← h.keyBytes,← h.hashBytes]
    exact f.nonce

theorem initial_cost (s : CPU) : (initialEvents s).length ≤ 2048 := by
  have count (q : CPU) (n : Nat) : (keyEvents q n).length = n * keyCode.length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold keyEvents at *
      rw [Copy.trace,List.length_append,ih,PointMul.RISCV64.observations_length,Nat.succ_mul]
  simp only [initialEvents,List.length_append,PointMul.RISCV64.observations_length,count]
  decide +kernel

inductive MiddlePath (base : BitVec 64) (s : CPU) (d e : Fn) (key hash : Vector UInt8 32) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {t first last}
      (init : Crypto.RISCV64.Linked.Replay (program base) s first (initialState s))
      (body : BodyPath base (initialState s) d e key hash last t) (limit : first.length ≤ 2048) :
    MiddlePath base s d e key hash (first ++ last) t

theorem StartUp.middle_pair {d₂ e₂ key₂ hash₂}
    (h : StartUp base s d e key hash) (g : StartUp base t d₂ e₂ key₂ hash₂)
    (same : SetupPair s t) :
    ∃ u w ev z z₂, MiddlePath base s d e key hash ev u ∧ MiddlePath base t d₂ e₂ key₂ hash₂ ev w ∧
      BodyResult base s u d e key hash z ∧ BodyResult base t w d₂ e₂ key₂ hash₂ z₂ := by
  obtain ⟨u,w,_,z,z₂,p,q,l,k⟩ := h.seeded.body_pair g.seeded h.inputs g.inputs
    (h.held.stack.trans (same.stack.trans g.held.stack.symm))
    (h.held.pool.trans (same.pool.trans g.held.pool.symm))
  have first := h.replay
  rw [initial_public same h.seed g.seed] at first
  exact ⟨_,_,_,z,z₂,.run first p (initial_cost t),.run g.replay q (initial_cost t),⟨l.result.before h.held h.stable,l.exactResult⟩,
    k.result.before g.held g.stable,k.exactResult⟩

end Crypto.Secp256k1.Sign.RISCV64
