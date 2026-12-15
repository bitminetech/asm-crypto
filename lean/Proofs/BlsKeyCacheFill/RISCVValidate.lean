import Proofs.BlsKeyCacheFill.RISCVActive
import Proofs.BlsG1Uncompress.ARMBytes

set_option maxRecDepth 20000
set_option maxHeartbeats 5400000

namespace Crypto.BlsKeyValidatePoint.RISCV64
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic)

theorem retire_cache_pair {left right : Addr} {s t : CPU}
    {envS : MemorySchedule (scopeAt left s).protected} {envT : MemorySchedule (scopeAt right t).protected}
    {m n : Machine} (eq : left = right) (pcS : s.pc = left) (pcT : t.pc = right)
    (hS : Resources left s) (hT : Resources right t) (same : SamePublic s t)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m s) (stateT : StateAgrees n t) :
    ∃ events mOut nOut u v, events.length ≤ instructionBound ∧
      Path (scopeAt left s) envS 0 m s events mOut u ∧
      Path (scopeAt right t) envT 0 n t events nOut v ∧ Result left s u ∧ Result right t v := by
  subst right
  exact retire_pair pcS pcT hS hT same boardS boardT stateS stateT

end Crypto.BlsKeyValidatePoint.RISCV64

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput Path restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes SamePublic)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem)
open EthLib.Cryptography.Bls (G1 Fp BLSPubkey)

open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsEthAggregatePubkeys (Stack)

variable {s b : Session} {a c w : CPU} {t u x : Position} {i : Nat}

structure Validating (s : Session) (i : Nat) (a : CPU) (t : Position) : Prop where
  running : Running s t
  entry : Arrival s.cpu.pc s.cpu t.cpu
  regs : InSlot (request s.origin) i t.cpu
  input : t.cpu.reg 10#5 = ((request s.origin).input i).base
  bytes : callerBytes t.cpu = (request s.origin).keyAt a.mem i
  frame : Held (request s.origin) a.mem (localCPU s t).mem
  saved : Intact (layoutAt s.origin) a.mem (localCPU s t).mem

structure Checked (s : Session) (i : Nat) (a : CPU) (u : Position) : Prop where
  result : Validated s.cpu.pc (request s.origin) i (layoutAt s.origin) a (localCPU s u)
  saved : Intact (layoutAt s.origin) a.mem (localCPU s u).mem

theorem Running.validate (run : Running s t) (vis : Visible s w t)
    (k : Called s.cpu.pc (request s.origin) i a w) (sp : a.reg 2#5 = (layoutAt s.origin).low)
    (hi : (request s.origin).active i) : Validating s i a t := by
  have ptr := (vis.reg _).symm.trans k.input
  have r := k.slot
  have keep := vis.held
  have safe := vis.saved
  rw [k.memory] at keep safe
  refine ⟨run,⟨vis.pc.symm.trans k.pc,(vis.reg _).symm.trans k.link,
    (vis.reg _).symm.trans (k.stack.trans sp),?_,(vis.reg _).symm.trans (k.output.trans sp)⟩,
    ⟨⟨(vis.reg _).symm.trans r.keys,(vis.reg _).symm.trans r.index,(vis.reg _).symm.trans r.bound,
      (vis.reg _).symm.trans r.cache⟩,(vis.reg _).symm.trans r.key,(vis.reg _).symm.trans r.entry⟩,
    ptr,?_,keep,safe⟩
  · rw [←s.request_eq]
    refine ⟨i,hi,?_⟩
    rw [callerInput,ptr]
    rfl
  · rw [callerBytes,ptr,←read_word_bytes,←keep.key s.valid hi,local_key]
    rfl

def validateScope (s : Session) (t : Position) :=
  BlsKeyValidatePoint.RISCV64.scopeAt (pointBase s.cpu.pc) t.cpu

theorem Validating.exclusive (r : Validating s i a t) (z : Addr)
    (h : (validateScope s t).exclusive z) :
    (layoutAt s.origin).callee.Contains z ∨ (⟨(layoutAt s.origin).low,144⟩ : Region).Contains z := by
  obtain ⟨stack,point⟩ := child_regions r.entry
  rcases h with h|h
  · rw [stack] at h;exact .inl h
  · rw [point] at h
    rw [←Stack.accumulator_eq]
    exact .inr h

theorem Validating.finish (r : Validating s i a t) (hi : (request s.origin).active i) {e : Events}
    (run : Route s t e u)
    (held : ∀ j ∈ e, ∀ a ∈ j, CallAccess (validateScope s t) (memoryEvent a))
    (z : BlsKeyValidatePoint.RISCV64.Result (pointBase s.cpu.pc) t.cpu u.cpu) :
    Checked s i a u := by
  have room := s.space hi
  obtain ⟨keep,safe⟩ := room.child_held (m := (localCPU s t).mem) (n := (localCPU s u).mem)
    (fun p h off away => run.unchanged held p (h.elim (s.held p) (s.saved p))
      (fun w => (r.exclusive p w).elim off away))
  have frame := r.frame.trans keep
  have k := r.regs
  have regs : InSlot (request s.origin) i (localCPU s u) :=
    ⟨⟨(z.saved _ (frameSlot_mem 2)).trans k.keys,(z.saved _ (frameSlot_mem 3)).trans k.index,
      (z.saved _ (frameSlot_mem 5)).trans k.bound,(z.saved _ (frameSlot_mem 4)).trans k.cache⟩,
      (z.saved _ (frameSlot_mem 10)).trans k.key,(z.saved _ (frameSlot_mem 11)).trans k.entry⟩
  refine ⟨⟨regs,z.pc.trans r.entry.link,z.stack.trans r.entry.stack,frame,
    z.status.trans (congrArg _ r.bytes),?_⟩,r.saved.trans safe⟩
  intro q h
  have eq := z.point q (by rw [r.bytes,←frame.key s.valid hi];exact h)
  rw [r.entry.scratch] at eq
  change readPoint (restrictMem (sc s.cpu) u.cpu.mem) _ = _
  simp only [readPoint,readWords,restricted_read64]
  exact eq

theorem validate_pair (same : Public s.origin b.origin) (hi : (request s.origin).active i)
    (key : (request s.origin).keyAt a.mem i = (request b.origin).keyAt c.mem i)
    (left : Validating s i a t) (right : Validating b i c x) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧
      e.length ≤ BlsKeyValidatePoint.RISCV64.instructionBound ∧
      Checked s i a u ∧ Checked b i c y := by
  have hj : (request b.origin).active i := by rw [←same.layout];exact hi
  have pc : s.cpu.pc = b.cpu.pc := same.pc
  have sp : s.cpu.reg 2#5 = b.cpu.reg 2#5 := same.stack
  have l := left.running
  have r := right.running
  have publicArgs : SamePublic t.cpu x.cpu := by
    refine ⟨?_,?_,?_,?_,left.bytes.trans (key.trans right.bytes.symm)⟩
    · rw [left.entry.stack,right.entry.stack,sp]
    · rw [left.input,right.input,same.layout]
    · rw [left.entry.scratch,right.entry.scratch,sp]
    · rw [left.entry.link,right.entry.link,pc]
  obtain ⟨e,m,n,v,w,bound,a,d,z,h⟩ := BlsKeyValidatePoint.RISCV64.retire_cache_pair
    (envS := restrictSchedule (shifted s.sched t.tick) (child_protected s.res left.entry))
    (envT := restrictSchedule (shifted b.sched x.tick) (child_protected b.res right.entry))
    (congrArg pointBase pc) left.entry.pc right.entry.pc
    (admit s.res left.entry l.path.choose_spec.path) (admit b.res right.entry r.path.choose_spec.path)
    publicArgs l.board r.board l.state r.state
  have ra : Route s t e ⟨v,m,t.tick+e.length⟩ :=
    ⟨rejoin (outer := sc s.cpu) (fun p h => .inl (child_exclusive s.res left.entry p h)) a,rfl,z.gp,z.tp⟩
  have rb : Route b x e ⟨w,n,x.tick+e.length⟩ :=
    ⟨rejoin (outer := sc b.cpu) (fun p h => .inl (child_exclusive b.res right.entry p h)) d,rfl,h.gp,h.tp⟩
  exact ⟨e,_,_,ra,rb,bound,left.finish hi ra a.owned z,right.finish hj rb d.owned h⟩

#print axioms validate_pair
end Crypto.BlsKeyCacheFill.RISCV64
