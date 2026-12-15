import Proofs.BlsAggregateKeys.RISCVBegin

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)
open Crypto.BlsFpFromBytes64.RISCV64 (double_write_window)
open Crypto.BlsG1Double (pointValue coordinates pointRegion)
open Crypto.BlsG1AddAffine (copied_point)
open Crypto.BlsFp12Conjugate (copied_outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 900000

structure Post (s : CPU) (m : Arm64.Memory) : Prop where
  value : ∀ p, reference (list s) = .ok p → pointValue m (output s).base = coordinates p
  failure : status (list s) ≠ 0#64 → ∀ p, (output s).Contains p → m.cells p = s.mem.cells p

structure Exit (s : Session) (t : Position) : Prop where
  running : Running s t
  pc : t.cpu.pc = s.cpu.pc + 208#64
  stack : t.cpu.reg 2#5 = s.cpu.reg 2#5 - 496#64
  value : t.cpu.reg 10#5 = status (list s.cpu)
  post : Post s.cpu t.cpu.mem
  savedEq : ∀ p, (slots s.cpu).Contains p →
    t.cpu.mem.cells p = (saved (localCPU s s.first)).mem.cells p

variable {s : Session} {t : Position}

theorem rejected_exit {val} (r : Returning s val t)
    (eq : val = status (list s.cpu)) (bad : ∀ p, reference (list s.cpu) ≠ .ok p) : Exit s t := by
  have v := s.res.placed
  refine ⟨r.active.running,r.pc,r.active.stack,r.statusEq.trans eq,
    ⟨fun p h => (bad p h).elim,?_⟩,fun p hit => r.active.memory p (s.saved_outside p hit)⟩
  intro _ p hit
  have away : ¬(layoutAt s.cpu).area.Contains p := fun h => v.outStack p ⟨hit,h⟩
  have outside : Outside s.cpu p :=
    ⟨.inr hit,fun h => away (v.good.inside 0 2768 (by change 0+2768 ≤ 3264;decide) p h),
      fun h => away (v.good.inside _ _ v.good.workspace_fits p h)⟩
  exact (r.active.memory p outside).trans
    (((saved_frame _ s.local_placed.good).outside s.local_placed.good p away).trans
      (local_owned s s.first p (.inr hit)))

theorem Running.outWrite (a : Running s t) :
    Write (localCPU s t) (output s.cpu).base 18 := by
  intro i hi
  apply double_write_window s.res.placed.dest s.res.placed.outputAligned _ (8 * i) (by simp)
    (by change 8 * i + 8 ≤ 144;omega)
  intro x h
  exact (local_write s t x (.inr h)).trans
    ((a.grants x (.inr (.inr h))).1.trans (s.res.writeOutput x h))

def commitTrace (z : CPU) := writtenTrace z ++ observations success (written z)

theorem publish {p} (h : Committing s p t) (ok : reference (list s.cpu) = .ok p) :
    ∃ u, Route s t (commitTrace (localCPU s t)) u ∧ Exit s u := by
  let z := localCPU s t
  have a := h.active.running
  have v := s.res.placed
  have sp : z.reg 2 = (layoutAt s.cpu).low := h.active.stack
  have out : z.reg 18 = (output s.cpu).base := h.output
  have pc : z.pc = s.cpu.pc + 182#64 := h.pc
  have sp5 : z.reg 2#5 = (layoutAt s.cpu).low := sp
  have out5 : z.reg 18#5 = (output s.cpu).base := out
  have first := written_path s.cpu z a.loaded a.exec pc
    (by rw [sp5];exact a.accRead) (by rw [out5];exact a.outWrite)
  obtain ⟨ret,mem,stack,loc⟩ := commit_effect z (by rw [out];exact v.dest)
    (by rw [sp];exact v.acc.1)
    (by rw [sp,out];exact fun x hit => v.outStack x ⟨hit.1,s.acc_inside x hit.2⟩)
  have site : (written z).pc = s.cpu.pc + 206#64 := by
    have eq := (success_effect (written z)).2.2.2.symm.trans loc
    rw [pc] at eq
    bv_omega
  have last := fragment_replay (fragments s.cpu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 site (first.keeps_code a.loaded)
    (first.keeps_exec a.exec) (by rw [success_bytes];exact ⟨rfl,trivial⟩)
  obtain ⟨u,r,vis⟩ := a.retire (first.append last)
  change Visible s (committed z) u at vis
  rw [out,sp] at mem
  refine ⟨u,r,a.next r,vis.pc.symm.trans (loc.trans ?_), (vis.reg _).symm.trans (stack.trans h.active.stack),
    (vis.reg _).symm.trans (ret.trans ?_),⟨?_,?_⟩,?_⟩
  · rw [pc,BitVec.add_assoc];rfl
  · rw [status,ok];rfl
  · intro q eq
    rw [ok] at eq
    cases eq
    have dest : (pointRegion (output s.cpu).base).Valid := v.dest
    refine (point_agrees u.cpu.mem (committed z).mem _ dest
      (fun x h => (vis.owned x (.inr h)).symm)).trans ?_
    rw [mem,copied_point]
    exact (point_agrees _ _ _ v.acc.1 (fun x h => local_owned s t x (s.acc x h))).trans h.value
  · simp [status,ok]
  · intro x hit
    have live := s.saved_outside x hit
    have away : ¬(output s.cpu).Contains x := fun hx => v.outStack x ⟨hx,s.saved_inside x hit⟩
    refine (vis.owned x live.1).symm.trans ?_
    change (committed z).mem.cells x = _
    rw [mem]
    exact (copied_outside _ _ _ 18 v.dest x away).trans
      ((local_owned s t x live.1).trans (h.active.memory x live))

end Crypto.BlsAggregateKeys.RISCV64
