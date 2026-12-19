import Proofs.BlsVerify.Layout
import Proofs.BlsCoreVerify.Protection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
namespace Crypto.BlsVerify

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsCoreVerify (wire publicKey Effect)
open Crypto.BlsXmd.ARM64 (Same)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {msg : Input l.child.hash l.msg} {dst : Input l.child.hash DST}
  {k j : Stack} {m n o : Arm64.Memory} {sc : BorrowScope} {code : Address}

structure Frame (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ p, ¬k.full.Contains p → n.cells p = m.cells p

theorem Frame.effect (h : Frame k m n) (l : Layout) : Effect l.child k m n :=
  ⟨h.access,fun p _ _ => h.outside p⟩

theorem Frame.saved (h : Frame k m n) (v : Space l k msg dst) (c : Contents l msg dst m) :
    Contents l msg dst n := by
  have eq : Same m n l.scratch := fun p x => h.outside p (fun y => v.work p ⟨y,x⟩)
  have word := eq.word v.valid.scratch 0 v.valid.header
  simp only [BlsXmd.ARM64.addr,BitVec.add_zero] at word
  exact ⟨⟨msg.keep c.message ((h.effect l).keep v.message),
    dst.keep c.tag ((h.effect l).keep v.tag)⟩,word.trans c.capacity⟩

theorem Nested.restore (h : Nested k j) (v : Space l k msg dst)
    (e : Effect l.child j n o) : Unchanged n o k.localFrame := by
  intro p hit
  have a := Stack.local_in v.room p hit
  apply e.frame p (fun w => v.work p ⟨a,v.valid.inside p w⟩) (fun w => v.out p ⟨a,w⟩)
  unfold Stack.full
  rw [h.sp]
  exact fun s => Stack.child_local v.room h.depth p ⟨s,hit⟩

structure Answer (l : Layout) (k : Stack) (m n : Arm64.Memory) (code : Address) : Prop where
  status : code = Crypto.BlsVerify.status l.msg l.scratch.bytes
  result : n.read64 l.output = Crypto.BlsVerify.result (publicKey l.child m) l.msg
    (wire l.child m) l.scratch.bytes (m.read64 l.output)
  effect : Effect l.child k m n
  failure : code ≠ 0 → Frame k m n

theorem Frame.short (h : Frame k m n) (v : Space l k msg dst) (bad : ¬l.fits) :
    Answer l k m n 1 := by
  have lt := Nat.lt_of_not_le bad
  refine ⟨?_,?_,h.effect l,fun _ => h⟩
  · rw [status,if_pos lt]
  · rw [result,if_pos lt]
    exact BlsPairingCheck.keep_word (fun p x => h.outside p (fun y => v.out p ⟨y,x⟩)) v.valid.output

theorem Frame.success (h : Frame k m n) (v : Space l k msg dst) (fit : l.fits)
    (g : Nested k j) (e : Effect l.child j n o)
    (r : BlsCoreVerify.Result l.child (publicKey l.child n) (wire l.child n) o) :
    Answer l k m o 0 := by
  have room : BlsCoreVerify.Space l.child k :=
    ⟨v.valid.child fit,v.room,v.key,v.signature,
      fun p z => v.work p ⟨z.1,v.valid.inside p z.2⟩,v.out⟩
  have kept := h.effect l
  have ge := Nat.not_lt_of_le fit
  refine ⟨?_,?_,kept.trans ⟨e.access,fun p w a b => e.frame p w a
    (fun x => b (g.inside v.room p x))⟩,fun bad => (bad rfl).elim⟩
  · rw [status,if_neg ge]
  · rw [result,if_neg ge,← BlsCoreVerify.key_preserved room kept,← kept.wire_eq room]
    exact r

#print axioms Frame.effect
#print axioms Frame.saved
#print axioms Nested.restore
#print axioms Frame.short
#print axioms Frame.success

end Crypto.BlsVerify
