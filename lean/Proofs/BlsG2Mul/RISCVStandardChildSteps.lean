import Proofs.BlsG2Mul.RISCVStandardCallState

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open EthLib.Cryptography.Bls (G2 G1)

variable {base : Word} {c : Invocation base} {s t : CPU} {q r : G2}

structure DoubleStep (c : Invocation base) (s t : CPU) (q : G2) (ev : Trace) extends
    Called c .double .result s t where
  run : Replay (linkedAt c.cpu) s ev t
  value : Holds t.mem (output c.cpu) q.double
  route : ∃ h : DoubleReady c (Child.double.entered s) q, ∃ e,
    Prepared .double c.cpu s (Child.double.entered s) ∧ doubleRoute (entry := c.cpu) h.resources e ∧ ev = Child.double.events s ++ e

theorem Active.double (a : Active c s) (pc : s.pc = c.cpu.pc+100#64)
    (x : Holds s.mem (work c.cpu) q) : ∃ t ev, DoubleStep c s t q ev := by
  let k := Child.double
  let u := k.entered s
  obtain ⟨head,prep,ready⟩ := a.enter k pc
  have h : DoubleReady c u q :=
    ⟨ready,prep.pc,prep.first.trans a.sp,prep.second.trans a.res,by rw [prep.memory]; exact x⟩
  obtain ⟨t,e,path,route,resumed,value,frame⟩ := double_path (entry := c.cpu) h.resources
  have tail : Replay (linkedAt c.cpu) u e t := path
  have run := head.append tail
  refine ⟨t,k.events s ++ e,⟨a.resume .result prep resumed run ?_,run,?_,h,e,prep,route,rfl⟩⟩
  · intro p away dest
    apply frame p
    rintro (written | stack)
    · change (pointRegion (u.reg 11)).Contains p at written
      rw [h.target] at written
      exact dest written
    · exact away (h.subset p stack)
  · change pointValue t.mem (u.reg 11) = BlsG2Double.reference (readPoint u.mem (u.reg 10)) at value
    rw [h.target,h.left] at value
    exact h.x.double value

def Child.input : Child → Slot | .add => .result | _ => .acc
def Child.dest : Child → Slot | .finish => .result | _ => .acc

def Child.second (k : Child) (entry : CPU) : Word :=
  if k = .add then Slot.selected.addr entry else (infinityRegion entry).base

structure AddStep (c : Invocation base) (k : Child) (s t : CPU) (q r : G2) (ev : Trace) extends
    Called c k k.dest s t where
  run : Replay (linkedAt c.cpu) s ev t
  value : Holds t.mem (k.dest.addr c.cpu) (G1.add q r)
  route : ∃ h : AddReady c (k.entered s) k.input k.dest q r, ∃ e,
    Prepared k c.cpu s (k.entered s) ∧ (k.entered s).reg 11 = k.second c.cpu ∧
    addRoute (entry := c.cpu) h.resources e ∧ ev = k.events s ++ e

theorem Active.add (a : Active c s) (k : Child) (isAdd : k ≠ .double)
    (pc : s.pc = c.cpu.pc+BitVec.ofNat 64 k.argumentOffset)
    (x : Holds s.mem (k.input.addr c.cpu) q) (y : Holds s.mem (k.second c.cpu) r) :
    ∃ t ev, AddStep c k s t q r ev := by
  let u := k.entered s
  obtain ⟨head,prep,ready⟩ := a.enter k pc
  have right : u.reg 11 = k.second c.cpu := by
    rw [prep.second,if_neg isAdd,a.sp,a.inf]
    cases k <;> rfl
  have h : AddReady c u k.input k.dest q r := by
    refine ⟨ready,?_,?_,?_,?_,?_,?_,by rw [prep.memory]; exact x,by rw [prep.memory,right]; exact y⟩
    · exact prep.pc.trans (if_neg isAdd)
    · rw [prep.first,a.res,a.sp]
      cases k <;> rfl
    · rw [right]
      cases k
      · exact .inr rfl
      · exact .inl rfl
      · exact .inr rfl
    · rw [prep.result isAdd,a.res,a.sp]
      cases k <;> first | contradiction | rfl
    · cases k <;> first | contradiction | decide
    · cases k <;> decide
  obtain ⟨t,e,path,route,resumed,value,frame⟩ := add_path (entry := c.cpu) h.resources
  have tail : Replay (linkedAt c.cpu) u e t := path
  have run := head.append tail
  refine ⟨t,k.events s ++ e,⟨a.resume k.dest prep resumed run ?_,run,?_,h,e,prep,right,route,rfl⟩⟩
  · intro p away dest
    apply frame p
    rintro (written | stack)
    · change (pointRegion (u.reg 12)).Contains p at written
      rw [h.target] at written
      exact dest written
    · exact away (h.stack ▸ show (BlsG2Add.RISCV64.stackRegion u).Contains p from stack)
  · change pointValue t.mem (u.reg 12) =
      BlsG2Add.reference (readPoint u.mem (u.reg 10)) (readPoint u.mem (u.reg 11)) at value
    rw [h.target,h.left] at value
    exact h.x.add h.y value

#print axioms Active.double
#print axioms Active.add
end Crypto.BlsG2Mul.Standard.RISCV64
