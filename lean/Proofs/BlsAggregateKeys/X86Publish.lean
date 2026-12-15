import Proofs.BlsAggregateKeys.X86Iteration
import Proofs.BlsAggregateKeys.X86Commit
import Proofs.BlsAggregateKeys.X86Restore
import Proofs.BlsSkToPk.X86CopyPermissions
import Proofs.BlsG1AddAffine.CopyValues

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsG1Double (pointValue coordinates pointRegion)
open Crypto.BlsG1AddAffine (copied_point)
open Crypto.BlsFp12Conjugate (copied_outside)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence copyEventsSeries)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_append parent_trace_length)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax)
open Crypto.BlsSkToPk.X86_64 (WordGrants xy_permissions)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append move move_effect)

set_option maxRecDepth 21000
set_option maxHeartbeats 5800000

structure Post (s : Cpu) (m : Arm64.Memory) : Prop where
  value : ∀ p, reference (list s) = .ok p → pointValue m (output s).base = coordinates p
  failure : status (list s) ≠ 0#64 → ∀ p, (output s).Contains p → m.cells p = (byteView s.mem).cells p
  frame : ∀ p, ¬(layoutAt s).area.Contains p → ¬(output s).Contains p → m.cells p = (byteView s.mem).cells p

variable {adx : Bool} {base : Val}

structure Exit (s : Session adx base) (t : Cpu) : Prop where
  pc : t.rip = base + 551#64
  stack : t.regs.get .rsp = s.cpu.regs.get .rsp - 488#64
  live : t.ms = none
  value : t.regs.get .rax = status (list s.cpu)
  post : Post s.cpu (byteView t.mem)
  saved : ∀ p, (layoutAt s.cpu).savedArea.Contains p →
    (byteView t.mem).cells p = (byteView (pushedMemory s.cpu 6)).cells p

variable {s : Session adx base} {t : Cpu}

theorem Active.outside (r : Active s t) (p : Address) (away : ¬(layoutAt s.cpu).area.Contains p) :
    (byteView t.mem).cells p = (byteView s.cpu.mem).cells p :=
  (r.memory.outside s.res.placed.good p away).trans ((saved_frame _ s.res.placed.good).outside s.res.placed.good p away)

theorem rejected_exit {val} (r : Returning s val t)
    (eq : val = status (list s.cpu)) (bad : ∀ p, reference (list s.cpu) ≠ .ok p) : Exit s t :=
  ⟨r.pc,r.active.stack,r.active.live,r.statusEq.trans eq,
    ⟨fun p h => (bad p h).elim,fun _ p hit => r.active.outside p (fun w => s.res.placed.outStack p ⟨hit,w⟩),
     fun p away _ => r.active.outside p away⟩,r.active.memory.saved s.res.placed.good⟩

def commitTrace (pc src dst : Val) : List Event :=
  ([(pc,move .rcx .rsp,[]),(pc+3#64,move .rdx .rbp,[])] ++ copyEventsSeries (pc+6#64) src dst 18) ++
    [(pc+6#64+252#64,clearEax,[])]

theorem commit_access (t : Cpu) (a : Authority) (live : t.ms = none)
    (g : WordGrants a (t.regs.get .rsp) (t.regs.get .rbp) 18) :
    DataGrants a commit t ∧
    parentTrace commit t = commitTrace t.rip (t.regs.get .rsp) (t.regs.get .rbp) := by
  obtain ⟨src,dst,_,ok,_,loc⟩ := output_args t live
  have grants := xy_permissions 18 _ a ok (by rw [src,dst];exact g)
  have final := copy_sequence 18 _ ok
  rw [commit_bytes,data_grants_append,data_grants_append,execute_append,parent_trace_append,
    parent_trace_append,execute_append,grants.2,loc,src,dst]
  refine ⟨⟨⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,grants.1⟩,
    ⟨[],rfl,by simp⟩,trivial⟩,?_⟩
  simp only [parentTrace,final.pc,loc]
  simp only [commitArgs,parentTrace,move_effect,live]
  rfl

def publishTrace (base : Val) (s : Cpu) (answer : Sum) :=
  match answer with
  | .ok _ => commitTrace (base + 291#64) (s.regs.get .rsp - 488#64) (output s).base
  | .error _ => []

theorem publish {p} (h : Committing s p t) (ok : reference (list s.cpu) = .ok p) :
    s.path t (publishTrace base s.cpu (.ok p)) (execute commit t) ∧ Exit s (execute commit t) := by
  have v := s.res.placed
  have src : t.regs.get .rsp = (layoutAt s.cpu).low := h.active.stack
  have vd : (pointRegion (output s.cpu).base).Valid := v.dest
  have inside x (hit : (pointRegion (layoutAt s.cpu).low).Contains x) :=
    v.good.inside _ _ v.good.workspace_fits x (v.good.acc_inside x hit)
  have grants : WordGrants s.rights (t.regs.get .rsp) (t.regs.get .rbp) 18 := by
    rw [h.output,src]
    intro i hi
    exact ⟨fun j hj => s.read _ (.inl (inside _ (point_hit v.acc.1 hi hj))),
      fun j hj => s.write _ (.inr (point_hit vd hi hj))⟩
  obtain ⟨data,events⟩ := commit_access t s.rights h.active.live grants
  obtain ⟨statusEq,mem,sp,live,pc⟩ := commit_effect t h.active.live
    (by rw [src];exact v.acc.1) (by rw [h.output];exact vd)
    (by rw [src,h.output];exact fun x hit => v.outStack x ⟨hit.2,inside x hit.1⟩)
  have last := fragment_replay fragments.2.2.2.2.2.2.2.2.2.1 h.pc h.active.code s.res.code data live
  rw [events,h.pc,h.active.stack,h.output] at last
  rw [h.output,src] at mem
  have outside (x : Address) (away : ¬(output s.cpu).Contains x) :
      (byteView (execute commit t).mem).cells x = (byteView t.mem).cells x := by
    rw [mem];exact copied_outside _ _ _ 18 v.dest x away
  refine ⟨embed_main last,?_,sp.trans h.active.stack,live,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [statusEq,status,ok];rfl
  · intro q eq
    rw [ok] at eq
    cases eq
    rw [mem,copied_point];exact h.value
  · simp [status,ok]
  · exact fun x a b => (outside x b).trans (h.active.outside x a)
  · intro x hit
    have within : (layoutAt s.cpu).area.Contains x :=
      v.good.inside _ _ (by change 3000-48+48 ≤ 3000;decide) x hit
    exact (outside x (fun live => v.outStack x ⟨live,within⟩)).trans (h.active.memory.saved v.good x hit)

theorem publish_result (h : done s (reference (list s.cpu)) t) :
    ∃ u, s.path t (publishTrace base s.cpu (reference (list s.cpu))) u ∧ Exit s u := by
  cases eq : reference (list s.cpu) with
  | ok p =>
    rw [eq] at h
    exact ⟨_,publish h eq⟩
  | error err =>
    rw [eq] at h
    have bad : ∀ p, reference (list s.cpu) ≠ .ok p := by simp [eq]
    cases err <;> exact ⟨t,.nil _,rejected_exit h (by rw [status,eq];rfl) bad⟩

end Crypto.BlsAggregateKeys.X86_64
