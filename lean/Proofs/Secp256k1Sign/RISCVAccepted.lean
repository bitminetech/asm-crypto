import Proofs.Secp256k1Sign.RISCVCallerView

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

structure Front (base : BitVec 64) (s : CPU) : Prop where
  entry : Initial base s
  code : BoundCode base s
  layout : CallerLayout s

structure Accepted (base : BitVec 64) (s : CPU) (d e : Fn) : Prop where
  front : Front base s
  start : StartUp base (tested s) d e (entryKey s) (entryHash s)
  publish : PublishAccess base (tested s)

inductive AcceptedPath (base : BitVec 64) (s : CPU) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {d e u t first middle last}
      (head : Crypto.RISCV64.Linked.Replay (program base) s first (tested s))
      (body : MiddlePath base (tested s) d e (entryKey s) (entryHash s) middle u)
      (tail : Crypto.RISCV64.Linked.Replay (program base) u last t)
      (pre : first.length ≤ 1024) (post : last.length ≤ 1024) :
    AcceptedPath base s (first ++ middle ++ last) t

structure AcceptedResult (base : BitVec 64) (s u t : CPU) (d e : Fn) (z : Slots) : Prop where
  initial : Accepted base s d e
  body : BodyResult base (tested s) u d e (entryKey s) (entryHash s) z
  returned : Completed z s u t

variable {base d e z} {s t u v : CPU}

theorem Front.replay (h : Front base s) :
    Crypto.RISCV64.Linked.Replay (program base) s (observations prefixCode s) (tested s) :=
  entry_replay h.entry h.code

theorem Accepted.paired {d₂ e₂} (h : Accepted base s d e)
    (g : Accepted base t d₂ e₂) (same : PublicCall s t) :
    ∃ o p ev u v z z₂, AcceptedPath base s ev o ∧ AcceptedPath base t ev p ∧
      AcceptedResult base s u o d e z ∧ AcceptedResult base t v p d₂ e₂ z₂ := by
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
    left.active.context.scalar.point.exec right.active.context.scalar.point.exec
    h.front.code.frameAligned g.front.code.frameAligned xs ys
    same.stack pool same.output result
  have pre : (observations prefixCode t).length ≤ 1024 := by rw [PointMul.RISCV64.observations_length]; decide +kernel
  exact ⟨_,_,_,u,v,z,z₂,.run first m r pre limit,.run g.front.replay n r' pre limit,⟨h,l,done⟩,g,k,done'⟩

theorem AcceptedResult.delivered (h : AcceptedResult base s u t d e z) :
    Delivered u.mem t.mem (s.reg 12) (t.reg 10) (expected s) := by
  rw [expected,← h.body.exactResult]
  exact h.returned.output

theorem AcceptedResult.previous (h : AcceptedResult base s u t d e z)
    (j : Nat) (fit : j < 64) :
    u.mem.cells (s.reg 12 + BitVec.ofNat 64 j) =
      s.mem.cells (s.reg 12 + BitVec.ofNat 64 j) := by
  have c := h.initial.front.entry
  have area := h.initial.publish.area
  rw [c.pointers.output] at area
  exact (h.body.result.stable.range area.outside j fit).trans (c.outside _ (h.initial.front.layout.destination j fit))

theorem AcceptedResult.outside (h : AcceptedResult base s u t d e z)
    (p : BitVec 64) (f : ¬ (frame s).Contains p)
    (w : ¬ (work ((tested s).reg 2) 992).Contains p)
    (dst : 64 ≤ (p - s.reg 12).toNat) :
    t.mem.cells p = s.mem.cells p :=
  (h.delivered.outside p dst).trans ((h.body.result.stable p w).trans (h.initial.front.entry.outside p f))

end Crypto.Secp256k1.Sign.RISCV64
