import Proofs.Secp256k1Sign.ARMCallerView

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

structure Front (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) : Prop where
  entry : Initial base s
  code : (program os base ()).CodeLoaded s.mem
  layout : CallerLayout s

structure Accepted (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) (d e : Fn) : Prop where
  front : Front fast os base a s
  start : StartUp fast os base a (tested s) d e (entryKey s) (entryHash s)
  publish : PublishAccess (tested s)

inductive AcceptedPath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (fpcr : BitVec 32) (s : State) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {d e u t first middle last}
      (head : Crypto.ARM64.Linked.LinkedExecution (program os base) s first (tested s))
      (body : MiddlePath fast os base a fpcr (tested s) d e (entryKey s) (entryHash s) middle u)
      (tail : Crypto.ARM64.Linked.LinkedExecution (program os base) u last t)
      (pre : first.length ≤ 1024) (post : last.length ≤ 1024) :
    AcceptedPath fast os base a fpcr s (first ++ middle ++ last) t

structure AcceptedResult (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s u t : State) (d e : Fn) (z : Slots) : Prop where
  initial : Accepted fast os base a s d e
  body : BodyResult fast os base a (tested s) u d e (entryKey s) (entryHash s) z
  returned : Completed z s u t

variable {fast os base a fpcr d e z} {s t u v : State}

theorem Front.replay (h : Front fast os base a s) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (decodedEvents prefixCode s) (tested s) :=
  entry_replay os h.entry h.code

theorem Accepted.paired (fpcr fp₂ : BitVec 32) {other d₂ e₂} (h : Accepted fast os base a s d e)
    (g : Accepted fast os base other t d₂ e₂) (same : PublicCall s t) :
    ∃ o p ev u v z z₂, AcceptedPath fast os base a fpcr s ev o ∧ AcceptedPath fast os base other fp₂ t ev p ∧
      AcceptedResult fast os base a s u o d e z ∧ AcceptedResult fast os base other t v p d₂ e₂ z₂ := by
  have c := h.front.entry
  have b := g.front.entry
  have first := h.front.replay
  rw [prefix_public c b same.stack same.key same.validity] at first
  obtain ⟨u,v,_,z,z₂,m,n,l,k⟩ := h.start.middle_pair fpcr fp₂ g.start (c.setup b same)
  have left := l.result
  have right := k.result
  have result : (Sign.finish z.value).status = (Sign.finish z₂.value).status := by
    rw [l.exactResult,k.exactResult]
    simpa only [expected] using same.status
  have pool := left.held.pool.trans ((c.pool.trans b.pool.symm).trans right.held.pool.symm)
  have x := h.publish.exit left
  have y := g.publish.exit right
  obtain ⟨_,r,r',limit,done,done'⟩ := linked_return_pair c b x y
    (h.front.layout.return_ready c left) (g.front.layout.return_ready b right) left.pc right.pc
    left.active.context.scalar.point.code right.active.context.scalar.point.code
    same.stack pool same.output same.link result
  have pre : (decodedEvents prefixCode t).length ≤ 1024 := by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel
  exact ⟨_,_,_,u,v,z,z₂,.run first m r pre limit,.run g.front.replay n r' pre limit,⟨h,l,done⟩,g,k,done'⟩

theorem AcceptedResult.delivered (h : AcceptedResult fast os base a s u t d e z) :
    Delivered u.mem t.mem (s.readReg64 .x2) (t.readReg64 .x0) (expected s) := by
  rw [expected,← h.body.exactResult]
  exact h.returned.output

theorem AcceptedResult.previous (h : AcceptedResult fast os base a s u t d e z)
    (j : Nat) (fit : j < 64) :
    u.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 j) =
      s.mem.cells (s.readReg64 .x2 + BitVec.ofNat 64 j) := by
  have c := h.initial.front.entry
  have area := h.initial.publish.area
  rw [c.pointers.output] at area
  exact (h.body.result.stable.range area.outside j fit).trans (c.outside _ (h.initial.front.layout.destination j fit))

theorem AcceptedResult.outside (h : AcceptedResult fast os base a s u t d e z)
    (p : BitVec 64) (f : ¬ (frame s).Contains p)
    (w : ¬ (work ((tested s).sp) 928).Contains p)
    (dst : 64 ≤ (p - s.readReg64 .x2).toNat) :
    t.mem.cells p = s.mem.cells p :=
  (h.delivered.outside p dst).trans ((h.body.result.stable p w).trans (h.initial.front.entry.outside p f))

end Crypto.Secp256k1.Sign.ARM64
