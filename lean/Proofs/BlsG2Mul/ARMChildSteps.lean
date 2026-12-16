import Proofs.BlsG2Mul.ARMCallState

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open EthLib.Cryptography.Bls (G2 G1)

variable {base : Word} {c : Invocation base} {s t : State} {q r : G2}
abbrev Trace := List InstructionObservation

structure DoubleStep (c : Invocation base) (s t : State) (q : G2) (ev : Trace) extends
    Called c .double .result s t where
  run : LinkedExecution base s ev t
  value : Holds t.mem (output c.cpu) q.double
  route : ∃ h : DoubleReady c (Child.double.entered s) q, ∃ e,
    doubleRoute (base := base) h.resources e ∧ ev = Child.double.events s ++ e

theorem Active.double (a : Active c s) (pc : s.pc = base+176#64)
    (x : Holds s.mem (work c.cpu) q) : ∃ t ev, DoubleStep c s t q ev := by
  let k := Child.double
  let u := k.entered s
  have prep : Prepared k base s u := k.prepared pc
  obtain ⟨head,ready⟩ := a.enter k pc
  have h : DoubleReady c u q :=
    ⟨ready,prep.pc,prep.first.trans a.sp,prep.second.trans a.res,by rw [prep.memory]; exact x⟩
  obtain ⟨t,e,path,route,resumed,value,frame⟩ := double_path (base := base) h.resources
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 4 ∣ 8) (Nat.dvd_of_mod_eq_zero c.aligned_double)))
  have tail : LinkedExecution base u e t := path
  have run := head.append tail
  refine ⟨t,k.events s ++ e,⟨a.resume .result prep resumed run ?_,run,?_,h,e,route,rfl⟩⟩
  · intro p away dest
    apply frame p
    rintro (written | stack)
    · change (pointRegion (u.readReg64 .x1)).Contains p at written
      rw [h.target] at written
      exact dest written
    · exact away (h.subset p stack)
  · change pointValue t.mem (u.readReg64 .x1) = BlsG2Double.reference (readPoint u.mem (u.readReg64 .x0)) at value
    rw [h.target,h.left] at value
    exact h.x.double value

def Child.input : Child → Slot | .add => .result | _ => .acc
def Child.dest : Child → Slot | .finish => .result | _ => .acc

structure AddStep (c : Invocation base) (k : Child) (s t : State) (q r : G2) (ev : Trace) extends
    Called c k k.dest s t where
  run : LinkedExecution base s ev t
  value : Holds t.mem (k.dest.addr c.cpu) (G1.add q r)
  route : ∃ h : AddReady c (k.entered s) k.input k.dest q r, ∃ e,
    addRoute (base := base) h.resources e ∧ ev = k.events s ++ e

theorem Active.add (a : Active c s) (k : Child) (isAdd : k ≠ .double)
    (pc : s.pc = base+BitVec.ofNat 64 k.argumentOffset)
    (x : Holds s.mem (k.input.addr c.cpu) q) (y : Holds s.mem (Slot.selected.addr c.cpu) r) :
    ∃ t ev, AddStep c k s t q r ev := by
  let u := k.entered s
  have prep : Prepared k base s u := k.prepared pc
  obtain ⟨head,ready⟩ := a.enter k pc
  have h : AddReady c u k.input k.dest q r := by
    refine ⟨ready,?_,?_,?_,?_,?_,?_,by rw [prep.memory]; exact x,by rw [prep.memory]; exact y⟩
    · cases k <;> first | contradiction | exact prep.pc
    · rw [prep.first,a.res,a.sp]
      cases k <;> rfl
    · rw [prep.second,if_neg isAdd,a.sp]; rfl
    · rw [prep.result isAdd,a.res,a.sp]
      cases k <;> rfl
    · cases k <;> first | contradiction | decide
    · cases k <;> decide
  obtain ⟨t,e,path,route,resumed,value,frame⟩ := add_path (base := base) h.resources
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 4 ∣ 8) (Nat.dvd_of_mod_eq_zero c.aligned_add)))
  have tail : LinkedExecution base u e t := path
  have run := head.append tail
  refine ⟨t,k.events s ++ e,⟨a.resume k.dest prep resumed run ?_,run,?_,h,e,route,rfl⟩⟩
  · intro p away dest
    apply frame p
    rintro (written | stack)
    · change (pointRegion (u.readReg64 .x2)).Contains p at written
      rw [h.target] at written
      exact dest written
    · exact away (h.stack ▸ show (BlsG2Add.ARM64.stackRegion u).Contains p from stack)
  · change pointValue t.mem (u.readReg64 .x2) =
      BlsG2Add.reference (readPoint u.mem (u.readReg64 .x0)) (readPoint u.mem (u.readReg64 .x1)) at value
    rw [h.target,h.left,h.right] at value
    exact h.x.add h.y value

#print axioms Active.double
#print axioms Active.add
end Crypto.BlsG2Mul.ARM64
