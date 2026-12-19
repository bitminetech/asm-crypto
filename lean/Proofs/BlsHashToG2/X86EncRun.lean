import Proofs.BlsHashToG2.X86EncSetup
import Proofs.BlsHashToG2Point.X86Push

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFpToBytes.X86_64.StandardCall.HashCaller

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFpCanonical.X86_64.StandardCall (stack)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
variable {auth other : Authority}

open Crypto.BlsHashToG2 (fieldAt chunk Packing)
open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.Baseline

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {i : Fin 4}
  {s t : Cpu} {log : List Event}

structure Run (h : Ready l top base auth i s) (log : List Event) (t : Cpu) : Prop where

  path : LinkedReplay (family base) h.invoke.authority s log t
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  output : t.regs.get .r13 = s.regs.get .r13
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  frame : ∀ p, ¬(scope base s).exclusive p → (byteView t.mem).cells p = (byteView s.mem).cells p
  bytes : (fieldAt (byteView t.mem) l.output i).toList =
    reference (fieldAt (byteView s.mem) (savedAt top 248) i)

variable {h : Ready l top base auth i s}

theorem Run.advance {m : Arm64.Memory} (r : Run h log t)
    (v : Packing l top 3064 248 i.val m (byteView s.mem)) :
    Packing l top 3064 248 (i.val+1) m (byteView t.mem) ∧
      Same (byteView s.mem) (byteView t.mem) (Crypto.HMACSHA256.stackRegion top 248) := by
  apply v.advance h.geometry (byte_retained _ _) _ r.bytes
  intro p dest stk
  apply r.frame
  have dst : outputRegion s = chunk l.output i := h.output
  have stackEq : ownedStack s =
      Crypto.HMACSHA256.stackRegion (savedAt top 256) 280 := by
    change (⟨(s.regs.get .rsp) - 280#64,280⟩ : Region) = _
    rw [h.sp]
    rfl
  rw [← dst] at dest
  rw [← stackEq] at stk
  exact fun hit => hit.elim stk dest

theorem restore (h : Ready l top base auth i s) {a b c : List Event}
    (path : Path h.invoke a b c) : Run h (events h.invoke a b c) (finished h.invoke) := by
  have r := h.invoke.return_facts path.result
  have value := h.invoke.encoded_bytes path.result
  refine ⟨path.linked,r.live,r.stack,r.saved 3,r.pc,?_,?_⟩
  · intro p away
    have eq := path.linked.keeps_unwritable p (fun w => away (h.invoke.permissions.write p w))
    exact congrArg (fun x => some (none,x)) eq
  · change (readLimbs (finished h.invoke).mem (outputRegion s).base).bytes.toList =
      reference (readLimbs s.mem (inputRegion s).base).bytes at value
    rw [h.input,h.output,limbs_view,limbs_view] at value
    exact value

theorem pair (a : Ready l top base auth i s) (b : Ready l top base other i t)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ u v log, List.length log ≤ stepBound ∧ Run a log u ∧ Run b log v := by
  have same : SamePublic a.invoke b.invoke :=
    ⟨a.sp.trans b.sp.symm,a.first.trans b.first.symm,a.second.trans b.second.symm,link⟩

  obtain ⟨u,v,w,first⟩ := a.invoke.native_path
  obtain ⟨p,q,r,second⟩ := b.invoke.native_path
  have eq := public_trace same first second
  refine ⟨_,finished b.invoke,_,?_,restore a first,?_⟩
  ·
    have count (ops : List Instr) (s : Cpu) : (Crypto.HMACSHA256.X86_64.rangeEvents ops s).length = ops.length := by
      induction ops generalizing s with
      | nil => rfl
      | cons j tail ih => simp only [Crypto.HMACSHA256.X86_64.rangeEvents,List.length_cons,ih]
    simp only [events,List.length_append,List.length_singleton,count,first.child.wrapper.event_count,
      first.child.inner.event_count,first.child.tail.event_count,stepBound,
      Crypto.BlsFpCanonical.X86_64.StandardCall.stepBound]
    exact Nat.le_refl _
  · rw [eq]
    exact restore b second

#print axioms Run.advance
#print axioms restore
#print axioms pair

end Crypto.BlsFpToBytes.X86_64.StandardCall.HashCaller
