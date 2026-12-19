import Proofs.Secp256k1Sign.X86CallerView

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

structure Front (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  entry : Initial base a s
  code : BoundCode os base a s
  layout : CallerLayout s

structure Accepted (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) : Prop where
  front : Front fast os base a s
  start : StartUp fast os base a (tested s) d e (entryKey s) (entryHash s)
  publish : PublishAccess base a (tested s)

inductive AcceptedPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {d e u t first middle last}
      (head : Crypto.X86_64.Linked.LinkedReplay (family os base) a s first (tested s))
      (body : MiddlePath fast os base a (tested s) d e (entryKey s) (entryHash s) middle u)
      (tail : Crypto.X86_64.Linked.LinkedReplay (family os base) a u last t)
      (pre : first.length ≤ 1024) (post : last.length ≤ 1024) :
    AcceptedPath fast os base a s (first ++ middle ++ last) t

structure AcceptedResult (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s u t : Cpu) (d e : Fn) (z : Slots) : Prop where
  initial : Accepted fast os base a s d e
  body : BodyResult fast os base a (tested s) u d e (entryKey s) (entryHash s) z
  returned : Completed z s u t

variable {fast os base a d e z} {s t u v : Cpu}

theorem Front.replay (h : Front fast os base a s) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (parentTrace prefixCode s) (tested s) :=
  entry_replay h.entry h.code

theorem Accepted.paired {other d₂ e₂} (h : Accepted fast os base a s d e)
    (g : Accepted fast os base other t d₂ e₂) (same : PublicCall s t) :
    ∃ o p ev u v z z₂, AcceptedPath fast os base a s ev o ∧ AcceptedPath fast os base other t ev p ∧
      AcceptedResult fast os base a s u o d e z ∧ AcceptedResult fast os base other t v p d₂ e₂ z₂ := by
  have c := h.front.entry
  have b := g.front.entry
  have first := h.front.replay
  rw [prefix_public c b same.stack same.key] at first
  obtain ⟨u,v,_,z,z₂,m,n,l,k⟩ := h.start.middle_pair g.start (c.setup b same)
  have left := l.result
  have right := k.result
  have result : (Sign.finish z.value).status = (Sign.finish z₂.value).status := by
    rw [l.exactResult,k.exactResult]
    simpa only [expected] using same.status
  have pool := left.held.pool.trans ((c.pool.trans b.pool.symm).trans right.held.pool.symm)
  obtain ⟨x,xs⟩ := h.publish.exit left
  obtain ⟨y,ys⟩ := g.publish.exit right
  obtain ⟨_,r,r',limit,done,done'⟩ := linked_return_pair c b x y
    (h.front.layout.return_ready c left) (g.front.layout.return_ready b right) left.pc right.pc
    left.active.context.scalar.point.code right.active.context.scalar.point.code
    xs ys
    same.stack pool same.output result
  have pre : (parentTrace prefixCode t).length ≤ 1024 := by rw [ECDH.X86_64.parent_trace_length]; decide +kernel
  exact ⟨_,_,_,u,v,z,z₂,.run first m r pre limit,.run g.front.replay n r' pre limit,⟨h,l,done⟩,g,k,done'⟩

theorem AcceptedResult.delivered (h : AcceptedResult fast os base a s u t d e z) :
    Delivered (byteView u.mem) (byteView t.mem) (s.regs.get .rdx) (t.regs.get .rax) (expected s) := by
  rw [expected,← h.body.exactResult]
  exact h.returned.output

theorem AcceptedResult.previous (h : AcceptedResult fast os base a s u t d e z)
    (j : Nat) (fit : j < 64) :
    (byteView u.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 j) =
      (byteView s.mem).cells (s.regs.get .rdx + BitVec.ofNat 64 j) := by
  have c := h.initial.front.entry
  have area := h.initial.publish.area
  rw [c.pointers.output] at area
  exact (h.body.result.stable.range area.outside j fit).trans (c.outside _ (h.initial.front.layout.destination j fit))

theorem AcceptedResult.outside (h : AcceptedResult fast os base a s u t d e z)
    (p : BitVec 64) (f : ¬ (frame s).Contains p)
    (w : ¬ (work ((tested s).regs.get .rsp) 920).Contains p)
    (dst : 64 ≤ (p - s.regs.get .rdx).toNat) :
    (byteView t.mem).cells p = (byteView s.mem).cells p :=
  (h.delivered.outside p dst).trans ((h.body.result.stable p w).trans (h.initial.front.entry.outside p f))

end Crypto.Secp256k1.Sign.X86_64
