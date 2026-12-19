import Proofs.BlsFinalExponentiation.RISCVSetup

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)
open Crypto.HMACSHA256 (regionSlices_disjoint)

variable {base : Addr}

def prefixTrace (c : Invocation base) := guardTrace c.cpu ++ trace setupArgs (checkedState c.cpu)

theorem Invocation.saves_unchanged (c : Invocation base) (fit : needed ≤ c.size)
    (p : Addr) (held : (saves c.cpu).Contains p) : ¬Writable c.layout p := by
  intro changed
  rcases changed with child | ⟨i,mutable,inside⟩
  · change (children c.cpu).Contains p at child
    rw [children_eq] at child
    rw [saves_eq] at held
    exact regionSlices_disjoint (stack c.cpu) 0 3728 3728 112 c.stackValid (by decide)
      (by exact of_decide_eq_true rfl) p ⟨child,held⟩
  · have stackHit := c.save_inside p held
    rcases Slot.writable c.entry.valid fit (c.layoutValid fit) mutable p inside with dst | work
    · exact c.entry.stackOutput p ⟨stackHit,dst⟩
    · exact c.entry.stackWork p ⟨stackHit,work⟩

theorem completed (c : Invocation base) {s t : CPU} {events : List (List Observation)}
    (fit : needed ≤ c.size) (start : Captured c s)
    (done : Complete c.start c.ambient (savedBase c.cpu) c.layout s t events) :
    AtRestore c t (prefixTrace c ++ events) := by
  have outside (p : Addr) (away : ¬Writable c.layout p) : t.mem.cells p = (saved c.cpu).mem.cells p :=
    (done.frame.cells p away).trans (congrArg (fun m => Arm64.Memory.cells m p) start.memory)
  refine ⟨start.path.append done.path,done.cursor.pc,done.cursor.stack,
    fun r hr => (done.frame.platform r hr).trans (start.platform r hr),
    fun p hit => outside p (c.saves_unchanged fit p hit),
    ⟨?_,?_,?_⟩,?_⟩
  · change t.reg 10#5 = status c.size
    rw [done.cursor.result rfl,status,if_pos fit]
  · intro _
    have result := done.result
    rw [start.input] at result
    exact result
  · exact fun small => False.elim (Nat.not_lt_of_le fit small)
  · intro p away
    exact (outside p (fun hit => away (c.owns fit p hit))).trans
      (c.outside p (fun hit => away (.inl (c.save_inside p hit))))

structure SamePublic (c d : Invocation base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5
  src : c.cpu.reg 10#5 = d.cpu.reg 10#5
  work : c.cpu.reg 11#5 = d.cpu.reg 11#5
  result : c.cpu.reg 12#5 = d.cpu.reg 12#5
  size : c.size = d.size

variable {c d : Invocation base}

theorem SamePublic.layout (same : SamePublic c d) : c.layout = d.layout := by
  unfold Invocation.layout buffers children tableBase
  rw [same.src,same.result,same.work,same.size,same.stack,c.pc,d.pc]

theorem SamePublic.guardEq (same : SamePublic c d) : guardTrace c.cpu = guardTrace d.cpu :=
  guard_public (c.entry.pc.trans (c.pc.trans (d.pc.symm.trans d.entry.pc.symm))) same.stack same.work

theorem SamePublic.decisionEq (same : SamePublic c d) :
    (checkedState c.cpu).pc = (checkedState d.cpu).pc := by
  rw [(guard_run c).pc,(guard_run d).pc,c.pc,d.pc,same.size]

theorem SamePublic.saveEq (same : SamePublic c d) : savedBase c.cpu = savedBase d.cpu := by
  rw [savedBase,savedBase,same.stack]

def stepBound := 38 + bodyBound

theorem guard_count (s : CPU) : (guardTrace s).length = 18 := by
  simp only [guardTrace,entryTrace,List.length_append,trace,nativeEvents,List.length_map,observations_length]
  rfl

theorem exit_count (s : CPU) : (exitTrace s).length = 15 := by
  simp only [exitTrace,List.length_append,trace,nativeEvents,List.length_map,observations_length]
  rfl

theorem finish_pair {s t : CPU} {events : List (List Observation)} (same : SamePublic c d)
    (a : AtRestore c s events) (b : AtRestore d t events) (bound : events.length ≤ 23 + bodyBound) :
    ∃ u v e, e.length ≤ stepBound ∧ Path c.start c.ambient c.cpu e u ∧
      Path d.start d.ambient d.cpu e v ∧ NativeResult c u ∧ NativeResult d v := by
  have eq := exit_public (s := s) (t := t) (by rw [a.pc,b.pc,c.pc,d.pc]) (by rw [a.sp,b.sp,same.saveEq])
  exact ⟨_,_,_,by rw [List.length_append,exit_count,stepBound]; omega,
    a.path.append a.replay,by rw [eq]; exact b.path.append b.replay,a.done,b.done⟩

theorem paired (c d : Invocation base) (same : SamePublic c d) :
    ∃ u v events, events.length ≤ stepBound ∧ Path c.start c.ambient c.cpu events u ∧
      Path d.start d.ambient d.cpu events v ∧ NativeResult c u ∧ NativeResult d v := by
  by_cases fit : needed ≤ c.size
  · have room : needed ≤ d.size := same.size ▸ fit
    have first := capture_run c fit
    have second := capture_run d room
    have other := second.cursor
    have can := second.canonical
    rw [← same.layout,← same.saveEq] at other
    rw [← same.layout] at can
    obtain ⟨s,t,middle,count,one,two⟩ := body_pair first.cursor other (c.pc.trans d.pc.symm) first.canonical can
    rw [same.layout,same.saveEq] at two
    have h := completed c fit first one
    have k := completed d room second two
    have eq : prefixTrace c = prefixTrace d := by
      have q := sized_phase_public wrapper_windows.2.2.2.2.2.1 public_checks.2.2.2.2.2.1 same.decisionEq
        (by intro r h; cases h)
      simp only [prefixTrace,trace,same.guardEq,q]
    rw [← eq] at k
    apply finish_pair same h k
    simp only [prefixTrace,List.length_append,guard_count,trace,nativeEvents,List.length_map,observations_length]
    exact Nat.add_le_add (by exact Nat.le_refl 23) count
  · have little := Nat.lt_of_not_ge fit
    have small : d.size < needed := same.size ▸ little
    have a := short_path (guard_run c) little
    have b := short_path (guard_run d) small
    have eq : trace short (checkedState c.cpu) = trace short (checkedState d.cpu) :=
      congrArg nativeEvents (sized_phase_public wrapper_windows.2.2.2.2.1 public_checks.2.2.2.2.1
        same.decisionEq (by intro r h; cases h))
    rw [← same.guardEq,← eq] at b
    apply finish_pair same a b
    simp only [List.length_append,guard_count,trace,nativeEvents,List.length_map,observations_length]
    exact Nat.le_trans (by decide : 20 ≤ 23) (Nat.le_add_right 23 bodyBound)

#print axioms paired

end Crypto.BlsFinalExponentiation.RISCV64
