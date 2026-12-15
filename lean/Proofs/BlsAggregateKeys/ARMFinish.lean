import Proofs.BlsAggregateKeys.ARMResources

namespace Crypto.BlsAggregateKeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word decodedEvents)
open Crypto.BlsG1Uncompress.ARM64 (word_of_same_cells)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsG1AddAffine (copied_point)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside)
open Crypto.BlsG2Add.ARM64 (CopyReady)
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

structure Post (s : State) (m : Arm64.Memory) : Prop where
  value : ∀ p, reference (list s) = .ok p → pointValue m (output s).base = coordinates p
  failure : status (list s) ≠ 0#64 → ∀ p, (output s).Contains p → m.cells p = s.mem.cells p
  frame : ∀ p, ¬(layoutAt s).area.Contains p → ¬(output s).Contains p → m.cells p = s.mem.cells p

structure Result (s out : State) : Prop where
  status : out.readReg64 .x0 = BlsAggregateKeys.status (list s)
  post : Post s out.mem
  pc : out.pc = s.readReg64 .lr
  stackRestored : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

structure Exit (s t : State) : Prop where
  pc : t.pc = s.pc + 296#64
  stack : t.sp = s.sp - 528#64
  live : t.status = .Running
  value : t.readReg64 .x0 = status (list s)
  post : Post s t.mem
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.cells p = (frameMem s 96#64).cells p

variable {s t : State}

theorem Active.outside (r : Active s t) (g : (layoutAt s).Good) (p : Address)
    (away : ¬(layoutAt s).area.Contains p) : t.mem.cells p = s.mem.cells p :=
  (r.memory.outside g p away).trans ((saved_frame s g).outside g p away)

theorem rejected_exit {val} (r : Returning s val t) (v : Placed s)
    (eq : val = status (list s)) (bad : ∀ p, reference (list s) ≠ .ok p) : Exit s t :=
  ⟨r.pc,r.active.stack,r.active.live,r.statusEq.trans eq,
    ⟨fun p h => (bad p h).elim,fun _ p hit => r.active.outside v.good p (fun w => v.outStack p ⟨hit,w⟩),
     fun p away _ => r.active.outside v.good p away⟩,r.active.memory.saved v.good⟩

def publishTrace (s : State) (answer : Sum) :=
  match answer with
  | .ok _ => commitTrace (s.pc + 212#64) (s.sp - 528#64) (output s).base
  | .error _ => []

theorem publish {p} (r : Resources s) (h : Committing s p t) (ok : reference (list s) = .ok p) :
    LinkedExecution (imageAt s.pc) t (publishTrace s (.ok p)) (runDecoded commit t) ∧
      Exit s (runDecoded commit t) := by
  obtain ⟨_,path⟩ := h.active.path
  have v := r.placed
  have src : t.sp = (layoutAt s).low := h.active.stack
  have ready : CopyReady t t.sp (t.readReg64 .x20) 9 := by
    rw [h.output,src]
    refine ⟨v.acc.1,v.dest,?_,?_,?_⟩
    · exact fun x hit => v.outStack x ⟨hit.1,v.good.inside _ _ v.good.workspace_fits x (v.good.acc_inside _ hit.2)⟩
    · intro i
      exact keeps_read path _ _ (caller_region_read _ _ v.acc.1
        (fun x hit => r.addition.readStack x (v.good.inside _ _ v.good.workspace_fits x
          (v.good.acc_inside _ hit))) _ _ (by change 8 * i.val + 8 ≤ 144;omega))
    · intro i
      exact keeps_write path _ _ (caller_region_write _ _ v.dest r.outputWrite _ _
        (by change 8 * i.val + 8 ≤ 144;omega))
  obtain ⟨statusEq,mem,sp,live,pc⟩ := commit_effect t ready
  have last := segment fragments.2.2.2.2.2.2.2.2.2.1 h.pc (path.keeps_code r.code) (live.trans h.active.live)
  rw [commit_events _ ready,h.pc,h.active.stack,h.output] at last
  rw [h.output,src] at mem
  have outside (x : Address) (away : ¬(output s).Contains x) :
      (runDecoded commit t).mem.cells x = t.mem.cells x := by
    rw [mem];exact copied_outside _ _ _ 18 v.dest x away
  refine ⟨last,?_,sp.trans h.active.stack,live.trans h.active.live,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [statusEq,status,ok];rfl
  · intro q eq
    rw [ok] at eq
    cases eq
    rw [mem,copied_point];exact h.value
  · simp [status,ok]
  · exact fun x a b => (outside x b).trans (h.active.outside v.good x a)
  · intro x hit
    have inside : (layoutAt s).area.Contains x :=
      v.good.inside _ _ (by change 3168-96+96 ≤ 3168;decide) x hit
    exact (outside x (fun live => v.outStack x ⟨live,inside⟩)).trans (h.active.memory.saved v.good x hit)

theorem publish_result (r : Resources s) (h : done s (reference (list s)) t) :
    ∃ u, LinkedExecution (imageAt s.pc) t (publishTrace s (reference (list s))) u ∧ Exit s u := by
  cases eq : reference (list s) with
  | ok p =>
    rw [eq] at h
    exact ⟨_,publish r h eq⟩
  | error err =>
    rw [eq] at h
    have bad : ∀ p, reference (list s) ≠ .ok p := by simp [eq]
    cases err <;> exact ⟨t,.nil _ (by unfold done at h;exact h.active.live),
      rejected_exit h r.placed (by rw [status,eq];rfl) bad⟩

def exitTrace (s : State) := returnEvents (s.pc+296#64) (s.sp-528#64) (s.readReg64 .lr)

theorem finish {e} (r : Resources s) (path : LinkedExecution (imageAt s.pc) s e t)
    (h : Exit s t) :
    LinkedExecution (imageAt s.pc) s (e ++ exitTrace s) (returned t) ∧ Result s (returned t) := by
  have fit : 3072+96 ≤ (layoutAt s).bytes := by change _ ≤ 3168;decide
  have v : (layoutAt s).savedArea.Valid := r.placed.good.extent _ _ fit
  have start : (layoutAt s).savedArea.base = s.sp - 96#64 := by rw [r.placed.good.saved_eq];rfl
  have fits (i : Fin 12) : 8 * i.val + 8 ≤ (layoutAt s).savedArea.bytes := by
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega
  have saved (i : Fin 12) :
      t.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have eq := word_of_same_cells _ v _ (fits i) h.saved
    rw [start] at eq
    rw [eq,frameMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have read (i : Fin 12) :
      t.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← start]
    exact keeps_read path _ _ (caller_region_read _ _ v
      (fun p hit => r.addition.readStack p (r.placed.good.inside _ _ fit p hit)) _ _ (fits i))
  have z := finish_effect s t h.stack r.addition.aligned h.live read saved
  have last := segment fragments.2.2.2.2.2.2.2.2.2.2.1 h.pc (path.keeps_code r.code) z.live
  rw [z.events,h.pc,h.stack] at last
  exact ⟨path.append last,z.value.trans h.value,by rw [z.memory];exact h.post,z.pc,z.stack,z.live,z.saved⟩

end Crypto.BlsAggregateKeys.ARM64
