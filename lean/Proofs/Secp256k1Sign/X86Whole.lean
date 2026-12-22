import Proofs.Secp256k1Sign.X86Accepted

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
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.X86_64 (savedReg)

def stackFootprint (s : Cpu) (p : BitVec 64) :=
  (frame s).Contains p ∨ (work ((tested s).regs.get .rsp) 920).Contains p

structure SignResult (s t : Cpu) : Prop where
  status : t.regs.get .rax = BitVec.ofNat 64 (expected s).status
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none
  unchanged : (expected s).output = none → ∀ i : Fin 64,
    (byteView t.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
      (byteView s.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 i.val)
  length : ∀ b, (expected s).output = some b → b.size = 64
  byte : ∀ b, (expected s).output = some b → ∀ i : Fin b.size,
    (byteView t.mem).read8 (s.regs.get .rdx + BitVec.ofNat 64 i.val) = (b[i.val]).toBitVec
  outside : ∀ p, ¬ stackFootprint s p → 64 ≤ (p - s.regs.get .rdx).toNat →
    (byteView t.mem).cells p = (byteView s.mem).cells p

inductive SignPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) : List Crypto.X86_64.Event → Cpu → Prop where
  | reject {events} (path : Crypto.X86_64.Linked.LinkedReplay (family os base) a s events (rejected s))
      (limit : events.length ≤ 1024) :
    SignPath fast os base a s events (rejected s)
  | accept {events t} (path : AcceptedPath fast os base a s events t) :
    SignPath fast os base a s events t

variable {fast os base a d e z} {s t u : Cpu}

theorem Rejected.result (h : Rejected s t) (bad : valid (inputValue s) = false)
    (layout : CallerLayout s) : SignResult s t := by
  have ref : expected s = .invalidKey := by
    unfold expected
    exact rejected_key (entryHash s) (key := entryKey s) bad
  refine ⟨?_,h.pc,h.stack,h.saved,h.live,?_,?_,?_,?_⟩
  · rw [ref]; exact h.status
  · intro _ j
    simp only [byteView,Arm64.Memory.ofFn,h.outside _ (layout.destination j.val j.isLt)]
  · rw [ref]; simp [Result.output]
  · rw [ref]; simp [Result.output]
  · intro p hp _
    simp only [byteView,Arm64.Memory.ofFn,h.outside p (fun hit => hp (.inl hit))]

theorem AcceptedResult.result (h : AcceptedResult fast os base a s u t d e z) : SignResult s t := by
  have q := h.returned
  have f := h.delivered
  refine ⟨f.code,q.pc,q.stack,q.saved,q.live,?_,f.length,f.byte,?_⟩
  · intro bad j
    rw [f.rejected bad]
    exact h.previous j.val j.isLt
  · intro p hp away
    exact h.outside p (fun hit => hp (.inl hit)) (fun hit => hp (.inr hit)) away

theorem Front.paired {other} (h : Front fast os base a s) (g : Front fast os base other t)
    (left : valid (inputValue s) = true → ∃ d e, Accepted fast os base a s d e)
    (right : valid (inputValue t) = true → ∃ d e, Accepted fast os base other t d e)
    (same : PublicCall s t) :
    ∃ u v ev, SignPath fast os base a s ev u ∧ SignPath fast os base other t ev v ∧ SignResult s u ∧ SignResult t v := by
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

end Crypto.Secp256k1.Sign.X86_64
