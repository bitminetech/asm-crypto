import Proofs.BlsFinalExponentiation.ARMCapture

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (element isCanonical)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Arm64 (State)

variable {base : Word}

def prefixTrace (c : Invocation base) :=
  guardTrace base c.cpu.sp (c.cpu.readReg64 .x1) c.size ++ setupTrace (base + 48#64) (c.cpu.sp - 96#64)

theorem Invocation.saves_unchanged (c : Invocation base) (fit : needed ≤ c.size)
    (p : Word) (held : (saves c.cpu).Contains p) : ¬Changed c.layout p := by
  intro changed
  rcases changed with child | ⟨i,mutable,inside⟩
  · change (children c.cpu).Contains p at child
    rw [children_eq] at child
    rw [saves_eq] at held
    exact regionSlices_disjoint (stack c.cpu) 0 3664 3664 96 c.stackValid (by decide)
      (by exact of_decide_eq_true rfl) p ⟨child,held⟩
  · have stackHit := c.save_inside p held
    rcases Slot.writable c.valid fit (c.layoutValid fit) mutable p inside with dst | work
    · exact c.stackOutput p ⟨stackHit,dst⟩
    · exact c.stackWork p ⟨stackHit,work⟩

theorem completed (c : Invocation base) {s t : State} {events : List InstructionObservation}
    (fit : needed ≤ c.size) (start : Captured c s)
    (done : Complete base (c.cpu.sp - 96#64) c.layout s t events) :
    AtRestore c t (prefixTrace c ++ events) := by
  have outside (p : Word) (away : ¬Changed c.layout p) : t.mem.cells p = (frameMem c.cpu 96#64).cells p :=
    (done.frame.cells p away).trans (congrArg (fun m => Arm64.Memory.cells m p) start.memory)
  refine ⟨start.path.append done.path,done.cursor.pc,done.cursor.stack,done.cursor.live,
    fun p hit => outside p (c.saves_unchanged fit p hit),start.platform.trans done.frame.platform,
    ⟨?_,?_,?_⟩,?_⟩
  · change t.readReg64 .x0 = status c.size
    rw [done.cursor.result rfl,status,if_pos fit]
  · intro _
    have result := done.result
    rw [start.input] at result
    exact result
  · exact fun small => False.elim (Nat.not_lt_of_le fit small)
  · intro p away
    exact (outside p (fun hit => away (c.owns fit p hit))).trans
      (c.saved p (fun hit => away (.inl (c.save_inside p hit))))

structure SamePublic (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr
  src : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0
  work : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1
  result : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2
  size : c.size = d.size

theorem SamePublic.layout {c d : Invocation base} (same : SamePublic c d) : c.layout = d.layout := by
  unfold Invocation.layout buffers children
  rw [same.src,same.result,same.work,same.size,same.stack]

def stepBound := 21 + bodyBound

theorem paired (c d : Invocation base) (same : SamePublic c d) :
    ∃ u v events, events.length ≤ stepBound ∧ LinkedExecution base c.cpu events u ∧
      LinkedExecution base d.cpu events v ∧ NativeResult c u ∧ NativeResult d v := by
  have left := guard_run c
  have right := guard_run d
  by_cases fit : needed ≤ c.size
  · have room : needed ≤ d.size := same.size ▸ fit
    have first := capture_run c left fit
    have second := capture_run d right room
    have other := second.cursor
    have can := second.canonical
    rw [← same.layout,← same.stack] at other
    rw [← same.layout] at can
    obtain ⟨s,t,middle,count,one,two⟩ := body_pair first.cursor other first.canonical can
    rw [same.layout,same.stack] at two
    obtain ⟨u,p,h⟩ := finish c (completed c fit first one)
    obtain ⟨v,q,k⟩ := finish d (completed d room second two)
    have eq : prefixTrace c = prefixTrace d := by
      unfold prefixTrace
      rw [same.stack,same.work,same.size]
    rw [← eq,← same.stack,← same.link] at q
    refine ⟨u,v,_,?_,p,q,h,k⟩
    rw [List.length_append,List.length_append]
    have start : (prefixTrace c).length = 14 := rfl
    have tail : (finalTrace base c.cpu.sp (c.cpu.readReg64 .lr)).length = 7 := rfl
    unfold stepBound
    omega
  · have little := Nat.lt_of_not_ge fit
    have small : d.size < needed := same.size ▸ little
    obtain ⟨_,a⟩ := short_path c left little
    obtain ⟨_,b⟩ := short_path d right small
    obtain ⟨u,p,h⟩ := finish c a
    obtain ⟨v,q,k⟩ := finish d b
    rw [← same.stack,← same.work,← same.size,← same.link] at q
    refine ⟨u,v,_,?_,p,q,h,k⟩
    exact Nat.le_trans (by decide : 19 ≤ 21) (Nat.le_add_right 21 bodyBound)

#print axioms paired

end Crypto.BlsFinalExponentiation.ARM64
