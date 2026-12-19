import Proofs.Secp256k1Sign.ARMAccepted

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
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def stackFootprint (s : State) (p : BitVec 64) :=
  (frame s).Contains p ∨ (work ((tested s).sp) 928).Contains p

structure SignResult (s t : State) : Prop where
  status : t.readReg64 .x0 = BitVec.ofNat 64 (expected s).status
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  live : t.status = .Running
  unchanged : (expected s).output = none → ∀ i : Fin 64,
    t.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 i.val) =
      s.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 i.val)
  length : ∀ b, (expected s).output = some b → b.size = 64
  byte : ∀ b, (expected s).output = some b → ∀ i : Fin b.size,
    t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (b[i.val]).toBitVec
  outside : ∀ p, ¬ stackFootprint s p → 64 ≤ (p - s.readReg64 .x2).toNat →
    t.mem.cells p = s.mem.cells p

inductive SignPath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) : List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | reject {events} (path : Crypto.ARM64.Linked.LinkedExecution (program os base) s events (rejected s))
      (limit : events.length ≤ 1024) :
    SignPath fast os base a fpcr s events (rejected s)
  | accept {events t} (path : AcceptedPath fast os base a fpcr s events t) :
    SignPath fast os base a fpcr s events t

variable {fast os base a fpcr d e z} {s t u : State}

theorem Rejected.result (h : Rejected s t) (bad : valid (inputValue s) = false)
    (layout : CallerLayout s) : SignResult s t := by
  have ref : expected s = .invalidKey := by
    unfold expected
    exact rejected_key (entryHash s) (key := entryKey s) bad
  refine ⟨?_,h.pc,h.stack,h.saved,h.live,?_,?_,?_,?_⟩
  · rw [ref]; exact h.status
  · intro _ j
    exact h.outside _ (layout.destination j.val j.isLt)
  · rw [ref]; simp [Result.output]
  · rw [ref]; simp [Result.output]
  · intro p hp _
    exact h.outside p (fun hit => hp (.inl hit))

theorem AcceptedResult.result (h : AcceptedResult fast os base a s u t d e z) : SignResult s t := by
  have q := h.returned
  have f := h.delivered
  refine ⟨f.code,q.pc,q.stack,q.saved,q.live,?_,f.length,f.byte,?_⟩
  · intro bad j
    rw [f.rejected bad]
    exact h.previous j.val j.isLt
  · intro p hp away
    exact h.outside p (fun hit => hp (.inl hit)) (fun hit => hp (.inr hit)) away

theorem Front.paired (fpcr fp₂ : BitVec 32) {other} (h : Front fast os base a s) (g : Front fast os base other t)
    (left : valid (inputValue s) = true → ∃ d e, Accepted fast os base a s d e)
    (right : valid (inputValue t) = true → ∃ d e, Accepted fast os base other t d e)
    (same : PublicCall s t) :
    ∃ u v ev, SignPath fast os base a fpcr s ev u ∧ SignPath fast os base other fp₂ t ev v ∧ SignResult s u ∧ SignResult t v := by
  cases good : valid (inputValue s) with
  | false =>
    have bad := same.validity.symm.trans good
    obtain ⟨ev,p,q,limit,l,k⟩ := rejected_pair os h.entry g.entry h.code g.code
      same.stack same.key same.link good bad
    exact ⟨_,_,ev,.reject p limit,.reject q limit,l.result good h.layout,k.result bad g.layout⟩
  | true =>
    obtain ⟨d,e,c⟩ := left good
    obtain ⟨d₂,e₂,b⟩ := right (same.validity.symm.trans good)
    obtain ⟨u,v,ev,_,_,_,_,p,q,l,k⟩ := c.paired fpcr fp₂ b same
    exact ⟨u,v,ev,.accept p,.accept q,l.result,k.result⟩

end Crypto.Secp256k1.Sign.ARM64
