import Proofs.BlsHashToG2.RISCVEncSetup
import Proofs.BlsHashToG2.RISCVEncNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

open Crypto.BlsHashToG2 (fieldAt chunk Packing)
open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.Baseline

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {i : Fin 4}
  {s t : CPU} {log : List (List Access)}

structure Run (h : Ready l top base i s) (log : List (List Access)) (t : CPU) : Prop where

  path : ∃ a b d e f p q r v, log = events a b d e f ∧
    BytesNative h.invoke s a b d e f p q r v t
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 20#5 = s.reg 20#5
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  pc : t.pc = s.reg 1
  frame : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p
  bytes : (fieldAt t.mem l.output i).toList =
    reference (fieldAt s.mem (savedAt top 304) i)

variable {h : Ready l top base i s}

theorem Run.advance {m : Arm64.Memory} (r : Run h log t)
    (v : Packing l top 3392 304 i.val m s.mem) :
    Packing l top 3392 304 (i.val+1) m t.mem ∧
      Same s.mem t.mem (Crypto.HMACSHA256.stackRegion top 304) := by

  obtain ⟨_,_,_,_,_,_,_,_,_,_,run⟩ := r.path
  have access : Retained s.mem t.mem := ⟨run.stable.permissions,run.stable.keeps_read⟩
  apply v.advance h.geometry access _ r.bytes
  intro p dest stk
  apply r.frame
  have dst : outputRegion s = chunk l.output i := h.output
  have stackEq : stackRegion s =
      Crypto.HMACSHA256.stackRegion (savedAt top 304) 400 := by
    change (⟨(s.reg 2) - 400#64,400⟩ : Region) = _
    rw [h.sp]
    rfl
  rw [← dst] at dest
  rw [← stackEq] at stk
  exact fun hit => hit.elim dest stk

theorem restore (h : Ready l top base i s) {a b d e f : List (List Access)} {p q r v : CPU}
    (run : BytesNative h.invoke s a b d e f p q r v t) : Run h (events a b d e f) t := by
  obtain ⟨pc,sp,kept,fixed⟩ := run.control rfl
  have value := run.value rfl
  have src : inputRegion s = chunk (savedAt top 304) i := h.input
  have dst : outputRegion s = chunk l.output i := h.output
  rw [src,dst] at value
  exact ⟨⟨a,b,d,e,f,p,q,r,v,rfl,run⟩,sp,kept 5,fixed 3 (by decide),fixed 4 (by decide),pc,run.frame,value⟩

theorem pair (a : Ready l top base i s) (b : Ready l top base i t)
    (link : s.reg 1 = t.reg 1) :
    ∃ u v log, List.length log ≤ stepBound ∧ Run a log u ∧ Run b log v := by
  have same : SamePublic a.invoke b.invoke :=
    ⟨a.sp.trans b.sp.symm,a.first.trans b.first.symm,a.second.trans b.second.symm,link⟩

  obtain ⟨_,_,_,_,_,_,_,_,_,u,x⟩ := bytes_native a.invoke (entry := s) rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,v,y⟩ := bytes_native b.invoke (entry := t) rfl
  have eq := public_trace same x.original y.original
  exact ⟨u,v,_,x.length,restore a x,eq.symm ▸ restore b y⟩

#print axioms Run.advance
#print axioms restore
#print axioms pair

end Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller
