import Proofs.BlsKeyCacheFill.ARMResources

namespace Crypto.BlsKeyCacheFill.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

variable {s b t x u y : State} {i : Nat}

structure Loop (s : State) (i : Nat) (t : State) : Prop where
  reached : Reached s t
  ready : Ready s.pc s i t

def nextEvents (pc sp : Word) := two (pc+320#64) (sp-240#64) (pc+72#64)

theorem Returning.path (a : Returning s.pc s i t) (r : Resources s) (hi : (request s).active i)
    (k : Reached s t) :
    LinkedExecution (imageAt s.pc) t (nextEvents s.pc s.sp) (next t) := by
  have path := next_path a.pc (k.code r) (a.live.trans r.live)
  rw [iterate_events,(a.advance (r.space hi)).pc,a.pc,a.stack] at path
  exact path

theorem Loop.begin (r : Resources s) :
    LinkedExecution (imageAt s.pc) s (beginTrace s) (started s) ∧ Loop s (request s).first (started s) := by
  have a := r.entry
  have p := start_path s r.code r.live a.init a.loads
  have h := start_effect s r.good r.valid r.apart a.init a.loads
  exact ⟨p,⟨⟨_,p⟩⟩,h.ready r.good r.valid r.apart⟩

theorem Loop.read (l : Loop s i t) (r : Resources s) :
    Request.read t.mem (request s).args = request s := l.ready.cursor.read_eq r.valid

theorem Loop.lookup (l : Loop s i t) (r : Resources s) (hi : (request s).active i) :
    Scanned s.pc (request s) i t (scan t) ∧ LinkedExecution (imageAt s.pc) t (scanTrace t) (scan t) :=
  scan_path l.ready.regs r.valid hi l.ready.pc (l.read r) (l.reached.code r)
    (l.ready.live.trans r.live) (l.reached.read r hi)

theorem Loop.hit (l : Loop s i t) (r : Resources s) (hi : (request s).active i)
    (yes : ((request s).entryAt t.mem i).hit ((request s).keyAt t.mem i)) :
    LinkedExecution (imageAt s.pc) t (scanTrace t ++ nextEvents s.pc s.sp) (next (scan t)) ∧
    Loop s (i+1) (next (scan t)) := by
  obtain ⟨q,h⟩ := l.lookup r hi
  have a := l.ready.toCycle.hit (r.space hi) q yes
  have path := h.append (a.path r hi (l.reached.next h))
  exact ⟨path,l.reached.next path,l.ready.hit_next (r.space hi) q yes⟩

theorem Loop.open_call (l : Loop s i t) (r : Resources s) (hi : (request s).active i)
    (no : ¬((request s).entryAt t.mem i).hit ((request s).keyAt t.mem i)) :
    LinkedExecution (imageAt s.pc) t (scanTrace t ++ launchTrace (scan t)) (launch s.pc (scan t)) ∧
    Validating s i (scan t) (launch s.pc (scan t)) := by
  obtain ⟨q,h⟩ := l.lookup r hi
  have site := q.pc
  rw [if_neg no] at site
  have run := h.append (launch_path site ((l.reached.next h).code r) (q.live.trans (l.ready.live.trans r.live)))
  exact ⟨run,l.ready.validate q (launch_effect q.slot site) (l.reached.next run).path r.live (r.separate i hi)⟩

theorem Loop.close_call (l : Loop s i t) (r : Resources s) (hi : (request s).active i)
    (no : ¬((request s).entryAt t.mem i).hit ((request s).keyAt t.mem i))
    (v : Checked s i (scan t) u) (atReturn : Reached s u) :
    LinkedExecution (imageAt s.pc) u (commitTrace u ++ nextEvents s.pc s.sp) (next (commit u)) ∧
    Loop s (i+1) (next (commit u)) ∧
    commitTrace u = storeEvents (s.pc+216#64) (s.sp-240#64) ((request s).slot i).base
      ((request s).input i).base (BlsKeyValidatePoint.status ((request s).keyAt t.mem i)) := by
  have q := (l.lookup r hi).1
  have k := v.result
  have room := r.space hi
  have access := atReturn.store r hi
  have run := commit_path room k.slot k.stack access k.pc (atReturn.code r)
    (k.live.trans (q.live.trans (l.ready.live.trans r.live)))
  have z := l.ready.toCycle.miss room q no k access
  have path := run.append (z.path r hi (atReturn.next run))
  refine ⟨path,⟨atReturn.next path,l.ready.miss_next room access q no k v.saved v.outside⟩,?_⟩
  rw [store_events room k.slot k.stack access,k.pc,k.status,q.memory]
  rfl

def roundBound := BlsKeyValidatePoint.ARM64.instructionBound + 64

theorem round_pair (same : Public s b) (ls : Resources s) (lb : Resources b)
    (l : Loop s i t) (r : Loop b i x) (hi : (request s).active i) :
    ∃ e u y, LinkedExecution (imageAt s.pc) t e u ∧ LinkedExecution (imageAt b.pc) x e y ∧
      e.length ≤ roundBound ∧ Loop s (i+1) u ∧ Loop b (i+1) y := by
  have hj : (request b).active i := by rw [←same.layout];exact hi
  have cur := r.ready.cursor
  rw [←same.layout] at cur
  obtain ⟨key,tagEq,hit⟩ := same.inputs.current ls.valid hi l.ready.cursor cur
  obtain ⟨q,_⟩ := l.lookup ls hi
  obtain ⟨z,_⟩ := r.lookup lb hj
  have ctrl : (scan t).pc = (scan x).pc := by
    rw [q.pc,z.pc,←same.layout,same.pc]
    simp only [hit]
  have eq : scanTrace t = scanTrace x := by
    rw [scan_events l.ready.regs ls.valid hi (l.read ls) (l.reached.read ls hi),
      scan_events r.ready.regs lb.valid hj (r.read lb) (r.reached.read lb hj),
      l.ready.pc,r.ready.pc,l.ready.stack,r.ready.stack,ctrl,←same.layout,tagEq,same.pc]
    simp only [layoutAt,same.stack]
  rw [same.layout] at key
  have k : (request s).keyAt (scan t).mem i = (request b).keyAt (scan x).mem i := by
    rw [q.memory,z.memory,same.layout,key]
  have h : ((request s).entryAt t.mem i).hit ((request s).keyAt t.mem i) ↔
      ((request b).entryAt x.mem i).hit ((request b).keyAt x.mem i) := by rw [←same.layout];exact hit
  have bound := scan_bound t
  by_cases yes : ((request s).entryAt t.mem i).hit ((request s).keyAt t.mem i)
  · obtain ⟨a,p⟩ := l.hit ls hi yes
    obtain ⟨d,f⟩ := r.hit lb hj (h.mp yes)
    refine ⟨_,_,_,a,?_,?_,p,f⟩
    · rw [eq,same.pc,same.stack];exact d
    · rw [List.length_append,show (nextEvents s.pc s.sp).length = 2 from rfl]
      unfold roundBound
      omega
  · have no := mt h.mpr yes
    obtain ⟨a,p⟩ := l.open_call ls hi yes
    obtain ⟨d,f⟩ := r.open_call lb hj no
    obtain ⟨e,u,y,pa,pb,n,v,w⟩ := validate_pair same.pc same.stack same.layout k p f
      (ls.space hi) (lb.space hj) (ls.validation i hi) (lb.validation i hj)
    obtain ⟨left,one,ce⟩ := l.close_call ls hi yes v (l.reached.next (a.append pa))
    obtain ⟨right,twoSteps,de⟩ := r.close_call lb hj no w (r.reached.next (d.append pb))
    obtain ⟨launchEq,count⟩ := launch_public (scan t) (scan x) ctrl
      (by rw [q.stack,z.stack,l.ready.stack,r.ready.stack];simp only [layoutAt,same.stack])
    refine ⟨_,_,_,(a.append pa).append left,?_,?_,one,twoSteps⟩
    · have ceq : commitTrace u = commitTrace y := by rw [ce,de,same.pc,same.stack,same.layout,key]
      rw [eq,launchEq,ceq,same.pc,same.stack]
      exact (d.append pb).append right
    · have zBound := store_bound u
      simp only [List.length_append,show (nextEvents s.pc s.sp).length = 2 from rfl,roundBound]
      omega

end Crypto.BlsKeyCacheFill.ARM64
