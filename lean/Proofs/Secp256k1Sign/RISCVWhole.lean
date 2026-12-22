import Proofs.Secp256k1Sign.RISCVAccepted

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
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def stackFootprint (s : CPU) (p : BitVec 64) :=
  (frame s).Contains p ∨ (work ((tested s).reg 2) 992).Contains p

structure SignResult (s t : CPU) : Prop where
  status : t.reg 10 = BitVec.ofNat 64 (expected s).status
  pc : t.pc = s.reg 1
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  unchanged : (expected s).output = none → ∀ i : Fin 64,
    t.mem.cells (s.reg 12 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.reg 12 + BitVec.ofNat 64 i.val)
  length : ∀ b, (expected s).output = some b → b.size = 64
  byte : ∀ b, (expected s).output = some b → ∀ i : Fin b.size,
    t.mem.read8 (s.reg 12 + BitVec.ofNat 64 i.val) = (b[i.val]).toBitVec
  outside : ∀ p, ¬ stackFootprint s p → 64 ≤ (p - s.reg 12).toNat →
    t.mem.cells p = s.mem.cells p

inductive SignPath (base : BitVec 64) (s : CPU) : List (List Crypto.RISCV64.Access) → CPU → Prop where
  | reject {events} (path : Crypto.RISCV64.Linked.Replay (program base) s events (rejected s))
      (limit : events.length ≤ 1024) :
    SignPath base s events (rejected s)
  | accept {events t} (path : AcceptedPath base s events t) :
    SignPath base s events t

variable {base d e z} {s t u : CPU}

theorem Rejected.result (h : Rejected s t) (bad : valid (inputValue s) = false)
    (layout : CallerLayout s) : SignResult s t := by
  have ref : expected s = .invalidKey := by
    unfold expected
    exact rejected_key (entryHash s) (key := entryKey s) bad
  refine ⟨?_,h.pc,h.stack,h.saved,?_,?_,?_,?_⟩
  · rw [ref]; exact h.status
  · intro _ j
    exact h.outside _ (layout.destination j.val j.isLt)
  · rw [ref]; simp [Result.output]
  · rw [ref]; simp [Result.output]
  · intro p hp _
    exact h.outside p (fun hit => hp (.inl hit))

theorem AcceptedResult.result (h : AcceptedResult base s u t d e z) : SignResult s t := by
  have q := h.returned
  have f := h.delivered
  refine ⟨f.code,q.pc,q.stack,q.saved,?_,f.length,f.byte,?_⟩
  · intro bad j
    rw [f.rejected bad]
    exact h.previous j.val j.isLt
  · intro p hp away
    exact h.outside p (fun hit => hp (.inl hit)) (fun hit => hp (.inr hit)) away

theorem Front.paired (h : Front base s) (g : Front base t)
    (left : valid (inputValue s) = true → ∃ d e, Accepted base s d e)
    (right : valid (inputValue t) = true → ∃ d e, Accepted base t d e)
    (same : PublicCall s t) :
    ∃ u v ev, SignPath base s ev u ∧ SignPath base t ev v ∧ SignResult s u ∧ SignResult t v := by
  cases good : valid (inputValue s) with
  | false =>
    have bad := same.validity.symm.trans good
    obtain ⟨ev,p,q,limit,l,k⟩ := linked_rejected_pair h.entry g.entry h.code g.code
      same.stack same.key good bad
    exact ⟨_,_,ev,.reject p limit,.reject q limit,l.result good h.layout,k.result bad g.layout⟩
  | true =>
    obtain ⟨d,e,c⟩ := left good
    obtain ⟨d₂,e₂,b⟩ := right (same.validity.symm.trans good)
    obtain ⟨u,v,ev,_,_,_,_,p,q,l,k⟩ := c.paired b same
    exact ⟨u,v,ev,.accept p,.accept q,l.result,k.result⟩

end Crypto.Secp256k1.Sign.RISCV64
