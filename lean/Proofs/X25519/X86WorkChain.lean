import Proofs.X25519.X86WorkReady
import Proofs.X25519.ARM64WorkChain

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Ladder.ARM64 (workAt workSite)

def fieldPC (index : Nat) : Nat :=
  if inside : index < 18 then prepareOffset (workSite ⟨index, inside⟩) else 799

private local instance : DecidableEq Arguments := fun x y =>
  if h : x.routine = y.routine ∧ x.localSlots = y.localSlots ∧ x.swapMask = y.swapMask then
    isTrue (by cases x; cases y; simp_all)
  else isFalse (by intro eq; subst y; exact h ⟨rfl, rfl, rfl⟩)

set_option maxRecDepth 16384 in
theorem work_location (i : Fin 18) :
    argumentsAt (workSite i) = workArguments (workAt i) ∧
    callOffset (workSite i) + 5 = fieldPC (i.val + 1) := by
  have all : ∀ i : Fin 18, argumentsAt (workSite i) = workArguments (workAt i) ∧
      callOffset (workSite i) + 5 = fieldPC (i.val + 1) := by decide +kernel
  exact all i

structure InvokedWork (base : Val) (authority : Authority) (site : Fin 24)
    (job : Work) (s out : Cpu) : Prop where
  effect : WorkResult base site job s out
  native : ∃ events, WorkReplay base authority job (called site s) events out

inductive WorkCalls (base : Val) (authority : Authority) :
    Nat → Nat → Cpu → Cpu → Prop where
  | nil (index : Nat) (s : Cpu) : WorkCalls base authority index 0 s s
  | cons {index count : Nat} {s mid out : Cpu} (inside : index < 18)
      (front : InvokedWork base authority (workSite ⟨index, inside⟩) (workAt ⟨index, inside⟩) s mid)
      (tail : WorkCalls base authority (index + 1) count mid out) :
      WorkCalls base authority index (count + 1) s out

theorem WorkCalls.fields {base : Val} {authority : Authority} {index n : Nat} {s out : Cpu}
    (path : WorkCalls base authority index n s out) :
    WorkTranscript ((workSchedule.drop index).take n) (fieldImage s) (fieldImage out) := by
  induction path with
  | nil => simp only [List.take_zero]; exact .nil _
  | @cons index n s mid out inside head tail ih =>
    obtain ⟨value, correct, fields⟩ := head.effect.output
    have workCount : workSchedule.length = 18 := by decide +kernel
    have size : index < workSchedule.length := by simpa only [workCount] using inside
    rw [← List.getElem_cons_drop size, List.take_succ_cons]
    exact .cons value correct (fields ▸ ih)

theorem WorkCalls.stack {base : Val} {authority : Authority} {index n : Nat} {s out : Cpu}
    (path : WorkCalls base authority index n s out) : out.regs.get .rsp = s.regs.get .rsp := by
  induction path with
  | nil => rfl
  | cons _ head _ ih => exact ih.trans head.effect.sp

theorem WorkCalls.keeps_saved {base : Val} {authority : Authority} {index n : Nat} {s out : Cpu}
    (path : WorkCalls base authority index n s out) (r : GPR) (saved : r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15]) :
    out.regs.get r = s.regs.get r := by
  induction path with
  | nil => rfl
  | cons _ head _ ih => exact ih.trans (head.effect.saved r saved)

theorem WorkCalls.keeps_cells {base : Val} {authority : Authority} {index n : Nat} {s out : Cpu}
    (path : WorkCalls base authority index n s out) (p : Val)
    (fields : ∀ slot : Slot, 32 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 slot.offset)).toNat)
    (stack : 80 ≤ (p - (s.regs.get .rsp - 80#64)).toNat) :
    (Crypto.X86_64.byteView out.mem).cells p = (Crypto.X86_64.byteView s.mem).cells p := by
  induction path with
  | nil => rfl
  | cons _ head _ ih =>
    exact (ih (by simpa only [head.effect.sp] using fields) (by simpa only [head.effect.sp] using stack)).trans
      (head.effect.cells p (fields _) stack)

theorem run_work_chain {base : Val} {authority : Authority} (n index : Nat) (fits : index + n ≤ 18) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (fieldPC index)) (ready : WorkReady base authority s) :
    ∃ out, WorkCalls base authority index n s out ∧ WorkReady base authority out ∧
      out.rip = base + BitVec.ofNat 64 (fieldPC (index + n)) := by
  induction n generalizing index s with
  | zero =>
    exact ⟨s, .nil _ _, ready, by simpa using pc⟩
  | succ n ih =>
    let current : Fin 18 := ⟨index, by omega⟩
    have begin : s.rip = base + BitVec.ofNat 64 (prepareOffset (workSite current)) := by
      have inside : index < 18 := current.isLt
      rw [fieldPC, dif_pos inside] at pc
      exact pc
    obtain ⟨w, path⟩ := invoke_work (workSite current) (workAt current) (work_location current).1 begin ready
    have more : (executeWork (workSite current) (workAt current) s).rip =
        base + BitVec.ofNat 64 (fieldPC (index + 1)) := by
      rw [w.pc, BitVec.add_assoc, ← BitVec.ofNat_add, (work_location current).2]
    obtain ⟨out, next, final, position⟩ := ih (index + 1) (by omega) _ more (w.ready ready)
    exact ⟨out, .cons current.isLt ⟨w, path⟩ next, final, by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using position⟩

end Crypto.X25519.Ladder.X86_64
