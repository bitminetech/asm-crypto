import Proofs.BlsG2Mul.X86StandardCallState

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg byteView)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open EthLib.Cryptography.Bls (G1 G2)
variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s t u : Cpu} {q r : G2} {k : Child}

structure Called (c : Invocation base) (k : Child) (s t : Cpu) : Prop where
  active : Active c t
  pc : t.rip = base + BitVec.ofNat 64 k.resume
  counter : t.regs.get .r12 = s.regs.get .r12

theorem Prepared.holds (h : Prepared c k s u) (i : Slot) (x : Holds (byteView s.mem) (i.addr c.cpu) q) :
    Holds (byteView u.mem) (i.addr c.cpu) q :=
  x.preserve (c.valid i) (fun p hit => h.frame p (fun z => c.child_slot i p ⟨c.childLink_inside p z,hit⟩))

theorem Active.resume (a : Active c s) (h : Prepared c k s (k.entered base s))
    (pc : t.rip = (k.entered base s).mem.readSize .q ((k.entered base s).regs.get .rsp))
    (sp : t.regs.get .rsp = (k.entered base s).regs.get .rsp + 8#64)
    (regs : ∀ i : Fin 6, t.regs.get (savedReg i) = (k.entered base s).regs.get (savedReg i))
    (live : t.ms = none)
    (outside : ∀ p, ¬(childStack c.cpu).Contains p → ¬(k.dest.region c.cpu).Contains p →
      t.mem.read p = (k.entered base s).mem.read p) : Called c k s t := by
  have frame (p : Val) (st : ¬(childStack c.cpu).Contains p) (out : ¬(k.dest.region c.cpu).Contains p) :
      t.mem.read p = s.mem.read p :=
    (outside p st out).trans (byte_from_cells (h.frame p (fun z => st (c.childLink_inside p z))))
  have keep (i : Fin 6) := (regs i).trans (k.saved base s a.live i)
  have active : Current c t := by
    apply a.toCurrent.advance live
    intro p hp
    have cell := frame p (fun z => hp (.inr (c.childStack_inside p z))) (fun z => hp (c.slot_exclusive k.dest p z))
    simp only [byteView,Arm64.Memory.ofFn,cell]
  rw [h.sp,BitVec.sub_add_cancel] at sp
  exact ⟨⟨active,sp,(keep 0).trans a.res,(keep 3).trans a.key,(keep 1).trans a.src,
    fun p hit => (frame p (fun z => c.childStack_saved p ⟨z,hit⟩)
      (fun z => c.slot_saved k.dest p ⟨z,hit⟩)).trans (a.slots p hit)⟩,pc.trans h.ret,keep 2⟩

structure DoubleStep (c : Invocation base) (s t : Cpu) (q : G2) (ev : Trace) extends Called c .double s t where
  run : Path c.cpu c.authority s ev t
  value : Holds (byteView t.mem) (output c.cpu) q.double
  route : ∃ h : DoubleReady c (doubleEntry base s) q, ∃ e,
    Prepared c .double s (doubleEntry base s) ∧ doubleRoute (base := base) h.resources t e ∧ ev = doubleHead s ++ e

theorem Active.double (a : Active c s) (pc : s.rip = base+332#64)
    (x : Holds (byteView s.mem) (work c.cpu) q) : ∃ t ev, DoubleStep c s t q ev := by
  let u := doubleEntry base s
  obtain ⟨head,p⟩ := a.enter .double pc
  have h : DoubleReady c u q := ⟨p.toNested,p.pc,p.first,p.second,p.holds .acc x⟩
  obtain ⟨t,e,path,route,effect⟩ := double_path (c := c) h.resources rfl
  have ret := effect.caller
  have v := effect.value
  refine ⟨t,doubleHead s ++ e,⟨a.resume p ret.pc ret.stack ret.saved ret.live ?_,head.append path,?_,h,e,p,route,rfl⟩⟩
  · intro addr st out
    apply effect.outside addr
    · exact fun hit => st (h.toNested.doubleInside addr hit)
    · change ¬(pointRegion (u.regs.get .rsi)).Contains addr
      rw [h.target]
      exact out
  · change pointValue (byteView t.mem) (u.regs.get .rsi) =
      BlsG2Double.reference (readPoint (byteView u.mem) (u.regs.get .rdi)) at v
    rw [h.target,h.left] at v
    exact h.x.double v

structure AddStep (c : Invocation base) (k : Child) (s t : Cpu) (q r : G2) (ev : Trace) extends Called c k s t where
  run : Path c.cpu c.authority s ev t
  value : Holds (byteView t.mem) (k.dest.addr c.cpu) (G1.add q r)
  route : ∃ h : AddReady c (k.entered base s) k.input k.dest q r, ∃ e,
    Prepared c k s (k.entered base s) ∧ addRoute (base := base) h.resources t e ∧ ev = k.events s ++ e

theorem Active.add (a : Active c s) (k : Child) (isAdd : k ≠ .double)
    (pc : s.rip = base+BitVec.ofNat 64 k.argumentOffset)
    (x : Holds (byteView s.mem) (k.input.addr c.cpu) q)
    (y : Holds (byteView s.mem) (Slot.selected.addr c.cpu) r) :
    ∃ t ev, AddStep c k s t q r ev := by
  let u := k.entered base s
  obtain ⟨head,p⟩ := a.enter k pc
  have h : AddReady c u k.input k.dest q r :=
    ⟨p.toNested,p.pc.trans (if_neg isAdd),p.first,p.second.trans (if_neg isAdd),p.result isAdd,
      by cases k <;> decide,by cases k <;> decide,p.holds _ x,p.holds _ y⟩
  obtain ⟨t,e,path,route,effect⟩ := add_path (c := c) h.resources rfl
  have ret := effect.caller
  have v := effect.value
  refine ⟨t,k.events s ++ e,⟨a.resume p ret.pc ret.stack ret.saved ret.live ?_,head.append path,?_,h,e,p,route,rfl⟩⟩
  · intro addr st out
    apply effect.outside addr
    · exact fun hit => st (h.toNested.addInside addr hit)
    · change ¬(pointRegion (u.regs.get .rdx)).Contains addr
      rw [h.target]
      exact out
  · change pointValue (byteView t.mem) (u.regs.get .rdx) =
      BlsG2Add.reference (readPoint (byteView u.mem) (u.regs.get .rdi))
        (readPoint (byteView u.mem) (u.regs.get .rsi)) at v
    rw [h.target,h.left,h.right] at v
    exact h.x.add h.y v

#print axioms Active.double
#print axioms Active.add
end Crypto.BlsG2Mul.Standard.X86_64
