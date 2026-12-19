import Proofs.BlsEthFastAggregateVerify.Layout
import Proofs.BlsFastVerify.Answer
import Proofs.BlsCoreVerify.Protection

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
namespace Crypto.BlsEthFastAggregateVerify

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsCoreVerify (wire)
open Crypto.BlsFastVerify (Effect)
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
  exact ⟨⟨(v.valid.key.read_eq (m := n) (n := m) (fun p x => h.outside p (fun y => v.key p ⟨y,x⟩))).trans c.header,
    msg.keep c.message ((h.effect l).keep v.message),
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
  status : code = Crypto.BlsEthFastAggregateVerify.status l.msg l.scratch.bytes
  result : n.read64 l.output = Crypto.BlsEthFastAggregateVerify.result (l.keys.keys m) l.msg
    (wire (l.child.core k) m) l.scratch.bytes (m.read64 l.output)
  effect : Effect l.child k m n
  failure : code ≠ 0 → Frame k m n

theorem Frame.short (h : Frame k m n) (v : Space l k msg dst) (bad : ¬l.fits) :
    Answer l k m n 1 := by
  have lt := Nat.lt_of_not_le bad
  refine ⟨?_,?_,h.effect l,fun _ => h⟩
  · rw [status,if_pos lt]
  · rw [result,if_pos lt]
    exact BlsPairingCheck.keep_word (fun p x => h.outside p (fun y => v.out p ⟨y,x⟩)) v.valid.output

theorem Frame.keys_eq (h : Frame k m n) (v : Space l k msg dst) :
    l.keys.keys n = l.keys.keys m :=
  v.valid.key.keys_eq (fun p x => h.outside p (fun y => v.key p ⟨y,x⟩))

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

theorem Frame.wire_eq (h : Frame k m n) (v : Space l k msg dst) :
    wire (l.child.core k) n = wire (l.child.core k) m := by
  apply Vector.ext
  intro i hi
  simp only [wire,BlsG2Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (h.outside _
    (fun y => v.signature _ ⟨y,caller_region_contains_offset _ v.valid.signature i hi⟩)))

theorem Frame.success (h : Frame k m n) (v : Space l k msg dst) (fit : l.verifies)
    (g : Nested k j) (e : Effect l.child j n o)
    (r : BlsFastVerify.Answer l.child j n o) :
    Answer l k m o 0 := by
  have kept := h.effect l
  have ge := Nat.not_lt_of_le fit.1
  refine ⟨?_,?_,kept.trans ⟨e.access,fun p w a b => e.frame p w a
    (fun x => b (g.inside v.room p x))⟩,fun bad => (bad rfl).elim⟩
  · rw [status,if_neg ge]
  · rw [result,if_neg ge,← h.keys_eq v,← h.wire_eq v]
    have nonempty : (l.keys.keys n).toArray.isEmpty = false := by
      simp [Array.isEmpty,BlsAggregateKeys.Header.count_eq,fit.2]
    rw [reference,EthLib.Cryptography.Bls.Signatures.ethFastAggregateVerify,nonempty]
    exact r

open EthLib.Cryptography.Bls.Signatures (G2_POINT_AT_INFINITY)

def infinityVerdict (l : Layout) (k : Stack) (m : Arm64.Memory) : Address :=
  if wire (l.child.core k) m = G2_POINT_AT_INFINITY then 1 else 0

theorem Frame.empty (h : Frame k m n) (v : Space l k msg dst) (fit : l.fits)
    (zero : l.keys.count = 0) :
    Answer l k m (n.write64 l.output (infinityVerdict l k n)) 0 := by
  have ge := Nat.not_lt_of_le fit
  refine ⟨?_,?_,(h.effect l).trans ⟨.store _ _ _,fun p _ z _ =>
    BlsPairingCheck.outside_store _ _ v.valid.output p z⟩,fun bad => (bad rfl).elim⟩
  · rw [status,if_neg ge]
  · have empty : (l.keys.keys m).toArray.isEmpty = true := by
      simp [Array.isEmpty,BlsAggregateKeys.Header.count_eq,zero]
    rw [result,if_neg ge,reference,EthLib.Cryptography.Bls.Signatures.ethFastAggregateVerify,
      if_pos empty,← h.wire_eq v]
    by_cases yes : wire (l.child.core k) n = G2_POINT_AT_INFINITY <;>
      simp [infinityVerdict,yes,Arm64.Memory.read64,Arm64.Memory.write64]

#print axioms Frame.effect
#print axioms Frame.saved
#print axioms Nested.restore
#print axioms Frame.short
#print axioms Frame.keys_eq
#print axioms Frame.wire_eq
#print axioms Frame.empty
#print axioms Frame.success

end Crypto.BlsEthFastAggregateVerify
