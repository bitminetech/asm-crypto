import Proofs.BlsKeyCacheFill.ARMAdmission

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes)
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s a t u : State} {i : Nat}

structure Validating (s : State) (i : Nat) (a t : State) : Prop where
  entry : ValidationEntry s.pc s t i
  called : Called s.pc (request s) i a t

theorem Ready.validate {w : State} (h : Ready s.pc s i w)
    (q : Scanned s.pc (request s) i w a)
    (k : Called s.pc (request s) i a t)
    (path : ∃ e, LinkedExecution (imageAt s.pc) s e t)
    (live : s.status = .Running)
    (sep : ∀ p, validateShared s.pc (keyView s i) p → ¬(request s).writable p) :
    Validating s i a t := by
  refine ⟨⟨k.pc,k.live.trans (q.live.trans (h.live.trans live)),k.stack.trans (q.stack.trans h.stack),
    k.input,k.output.trans k.stack.symm,path,?_,sep⟩,k⟩
  rw [k.memory,q.memory]
  exact h.frame

theorem Validating.bytes (v : Validating s i a t) :
    inputBytes t = (request s).keyAt a.mem i := by
  simp only [inputBytes,BlsG1Uncompress.ARM64.input,v.entry.input,v.called.memory,Request.keyAt]

structure Checked (s : State) (i : Nat) (a u : State) : Prop where
  result : Validated s.pc (request s) i (layoutAt s) a u
  saved : Intact (layoutAt s) a.mem u.mem
  outside : Outside (layoutAt s).area a.mem u.mem

theorem Validating.finish (v : Validating s i a t) (room : Space (request s) i (layoutAt s))
    (z : BlsKeyValidatePoint.ARM64.SerialResult t u) : Checked s i a u := by
  have changed : ∀ p, ¬(layoutAt s).callee.Contains p →
      ¬(⟨(layoutAt s).low,144⟩ : Region).Contains p → u.mem.cells p = a.mem.cells p := by
    rw [← v.entry.stack_eq,← v.entry.point_eq,← v.called.memory]
    exact fun p h k => z.frame p h (.inr k)
  obtain ⟨outside,saved⟩ := room.child changed
  have keep := Held.of_outside outside room.valid room.apart
  have r := v.called.slot
  have regs : InSlot (request s) i u :=
    ⟨⟨(z.saved 2).trans r.keys,(z.saved 3).trans r.index,(z.saved 4).trans r.bound,
      (z.saved 5).trans r.cache⟩,(z.saved 6).trans r.key,(z.saved 7).trans r.entry⟩
  refine ⟨⟨regs,z.pc.trans v.called.link,z.stackRestored.trans v.entry.stack,keep,
    z.status.trans (congrArg _ v.bytes),?_,z.live.trans (v.entry.live.symm.trans v.called.live)⟩,saved,outside⟩
  intro p hp
  have result := z.output p (by rw [v.bytes,←keep.key room.valid room.active];exact hp)
  rw [v.entry.point_eq] at result
  exact result

theorem validate_pair {b c x : State} (pc : s.pc = b.pc) (sp : s.sp = b.sp)
    (same : request s = request b) (key : (request s).keyAt a.mem i = (request b).keyAt c.mem i)
    (left : Validating s i a t) (right : Validating b i c x)
    (vs : Space (request s) i (layoutAt s)) (vb : Space (request b) i (layoutAt b))
    (ls : ValidationImage s.pc (keyView s i)) (lb : ValidationImage b.pc (keyView b i)) :
    ∃ e u y, LinkedExecution (imageAt s.pc) t e u ∧ LinkedExecution (imageAt b.pc) x e y ∧
      e.length ≤ BlsKeyValidatePoint.ARM64.instructionBound ∧
      Checked s i a u ∧ Checked b i c y := by
  have l := admit_validate vs.good ls left.entry
  have r := admit_validate vb.good lb right.entry
  have publicArgs : BlsKeyValidatePoint.ARM64.SamePublic t x := by
    have stack := left.entry.stack.trans ((congrArg (· - 240#64) sp).trans right.entry.stack.symm)
    refine ⟨stack,?_,?_,?_,left.bytes.trans (key.trans right.bytes.symm)⟩
    · rw [left.entry.input,right.entry.input,same]
    · rw [left.entry.point,right.entry.point,stack]
    · rw [left.called.link,right.called.link,pc]
  rw [← pc] at r
  obtain ⟨u,y,e,h,d,n,f,g⟩ := BlsKeyValidatePoint.ARM64.paired_serial l r publicArgs
  rw [pc] at d
  exact ⟨e,u,y,embed_validate h,embed_validate d,n,left.finish vs f,right.finish vb g⟩

end Crypto.BlsKeyCacheFill.ARM64
