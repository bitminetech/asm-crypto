import Proofs.X25519.RISCV64PreparedFrame
import Proofs.X25519.RISCV64MultiplyCall
import Proofs.X25519.ARM64WorkChain
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.X25519.Ladder.ARM64 (workSite workAt)
open Crypto.X25519.Invert.ARM64 (storeWords_eq)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def workPC (index : Nat) : Nat :=
  if fit : index < 18 then prepareOffset (workSite ⟨index, fit⟩) else 398

def executeWork (i : Fin 24) (job : Work) (s : CPU) : CPU :=
  let entered := called i s
  match job with
  | .add .. => execute Crypto.Ed25519.Add.RISCV64.program entered
  | .sub .. => execute Crypto.Ed25519.Sub.RISCV64.program entered
  | .mul .. => execute Crypto.X25519.Mul.Standard.RISCV64.program entered
  | .scale .. => execute Crypto.X25519.MulA24.RISCV64.program entered

theorem even_resume {base : Addr} (i : Fin 24) (alignment : base.toNat % 2 = 0) :
    (base + BitVec.ofNat 64 (callOffset i) + 4).toNat % 2 = 0 := by
  have table : ∀ i : Fin 24, (BitVec.ofNat 64 (callOffset i)).toNat % 2 = 0 := by decide +kernel
  simp only [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl]
  have off := table i
  omega

structure WorkResult (base : Addr) (i : Fin 24) (job : Work) (s out : CPU) : Prop where
  value : Work.returned (fieldImage s) job (fieldImage out job.target)
  image : fieldImage out = (fieldImage s).store job.target (fieldImage out job.target)
  ret : out.pc = base + BitVec.ofNat 64 (callOffset i) + 4
  saved : ∀ r, holdsWorkRegister r → out.reg r = s.reg r
  frame : ∀ p, 32 ≤ (p - (s.reg 2 + BitVec.ofNat 64 job.target.offset)).toNat →
    64 ≤ (p - (s.reg 2 - 64#64)).toNat → out.mem.cells p = s.mem.cells p

private theorem saved_work (s out : CPU) (i : Fin 24)
    (saved : ∀ r, holdsWorkRegister r → out.reg r = (called i s).reg r) :
    ∀ r, holdsWorkRegister r → out.reg r = s.reg r := by
  intro r held
  have different : r ≠ 1 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 := by
    simp only [holdsWorkRegister, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (saved r held).trans (call_keeps s i r different)

private theorem lift_scalar {base : Addr} {i : Fin 24} {job : Work} {s out : CPU}
    (ready : ScalarLeaves base i job s out) (even : base.toNat % 2 = 0) :
    WorkResult base i job s out := by
  obtain ⟨words, valid, memory⟩ := ready.output
  have saved := saved_work s out i ready.saved
  have image : fieldImage out = (fieldImage s).store job.target words.bytes := by
    unfold fieldImage
    rw [saved 2 (by simp [holdsWorkRegister]), memory, ARM64.fieldImage_store]
  have result : fieldImage out job.target = words.bytes := by rw [image, FieldImage.store, if_pos rfl]
  have link := aligned_link _ (even_resume i even)
  refine ⟨?_, ?_, ready.ret.trans link, saved, ?_⟩
  · rwa [result]
  · rwa [result]
  · intro p away _
    rw [memory, storeWords_eq]
    exact writeWords_outside _ _ _ _ _ away

theorem work_result {base : Addr} {i : Fin 24} {job : Work} {s : CPU}
    (args : CallEffect base i s) (plan : argumentsAt i = workArguments job) (even : base.toNat % 2 = 0) :
    WorkResult base i job s (executeWork i job s) := by
  cases job with
  | add d x y => exact lift_scalar (scalar_add args d x y plan) even
  | sub d x y => exact lift_scalar (scalar_sub args d x y plan) even
  | scale d x => exact lift_scalar (scalar_scale args d x plan) even
  | mul d x y =>
    have effect := multiply_value args d x y plan
    exact ⟨effect.output, effect.values, effect.ret.trans (aligned_link _ (even_resume i even)),
      saved_work s _ i effect.saved, effect.frame⟩

private local instance : DecidableEq Arguments := fun x y =>
  if h : x.routine = y.routine ∧ x.localSlots = y.localSlots ∧ x.swapMask = y.swapMask then
    isTrue (by cases x; cases y; simp_all)
  else isFalse (by intro eq; subst y; exact h ⟨rfl, rfl, rfl⟩)

set_option maxRecDepth 16384 in
theorem work_location (i : Fin 18) :
    argumentsAt (workSite i) = workArguments (workAt i) ∧ callOffset (workSite i) + 4 = workPC (i.val + 1) := by
  have all : ∀ i : Fin 18, argumentsAt (workSite i) = workArguments (workAt i) ∧
    callOffset (workSite i) + 4 = workPC (i.val + 1) := by decide +kernel
  exact all i

inductive WorkCalls (base : Addr) : Nat → Nat → CPU → CPU → Prop where
  | nil (index : Nat) (s : CPU) : WorkCalls base index 0 s s
  | cons {index count : Nat} {s mid out : CPU} (inside : index < 18)
      (front : WorkResult base (workSite ⟨index, inside⟩) (workAt ⟨index, inside⟩) s mid)
      (spent : mid = executeWork (workSite ⟨index, inside⟩) (workAt ⟨index, inside⟩) s)
      (tail : WorkCalls base (index + 1) count mid out) : WorkCalls base index (count + 1) s out

theorem WorkCalls.fields {base : Addr} {index n : Nat} {s out : CPU}
    (path : WorkCalls base index n s out) :
    WorkTranscript ((workSchedule.drop index).take n) (fieldImage s) (fieldImage out) := by
  induction path with
  | nil => simp only [List.take_zero]; exact .nil _
  | @cons index n s mid out inside head _ tail ih =>
    have workCount : workSchedule.length = 18 := by decide +kernel
    have size : index < workSchedule.length := by simpa only [workCount] using inside
    rw [← List.getElem_cons_drop size, List.take_succ_cons]
    exact .cons _ head.value (head.image ▸ ih)

theorem WorkCalls.saved {base : Addr} {index n : Nat} {s out : CPU}
    (path : WorkCalls base index n s out) (r : Reg) (held : holdsWorkRegister r) :
    out.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | cons _ head _ _ ih => exact ih.trans (head.saved r held)

theorem WorkCalls.frame {base : Addr} {index n : Nat} {s out : CPU}
    (path : WorkCalls base index n s out) (p : Addr)
    (fields : ∀ slot : Slot, 32 ≤ (p - (s.reg 2 + BitVec.ofNat 64 slot.offset)).toNat)
    (scratch : 64 ≤ (p - (s.reg 2 - 64#64)).toNat) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | cons _ first _ _ rest =>
    have sp := first.saved 2 (by simp [holdsWorkRegister])
    exact (rest (by simpa only [sp] using fields) (by simpa only [sp] using scratch)).trans
      (first.frame p (fields _) scratch)

theorem WorkCalls.last_pc {base : Addr} {index n : Nat} {s out : CPU}
    (path : WorkCalls base index n s out) (pc : s.pc = base + BitVec.ofNat 64 (workPC index)) :
    out.pc = base + BitVec.ofNat 64 (workPC (index + n)) := by
  induction path with
  | nil => exact pc
  | @cons index n s mid out inside head _ tail ih =>
    have next := head.ret
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Addr) from rfl, ← BitVec.ofNat_add,
      (work_location ⟨index, inside⟩).2] at next
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih next

theorem run_work_chain {base : Addr} (n index : Nat) (fits : index + n ≤ 18)
    (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 (workPC index)) (even : base.toNat % 2 = 0) :
    ∃ out, WorkCalls base index n s out ∧ out.pc = base + BitVec.ofNat 64 (workPC (index + n)) := by
  induction n generalizing index s with
  | zero => exact ⟨s, .nil _ _, by simpa using pc⟩
  | succ n ih =>
    let current : Fin 18 := ⟨index, by omega⟩
    have begin : s.pc = base + BitVec.ofNat 64 (prepareOffset (workSite current)) := by
      have inside : index < 18 := current.isLt
      rw [workPC, dif_pos inside] at pc
      exact pc
    have head := work_result (call_effect base (workSite current) s begin) (work_location current).1 even
    have next : (executeWork (workSite current) (workAt current) s).pc =
        base + BitVec.ofNat 64 (workPC (index + 1)) := by
      rw [head.ret, BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Addr) from rfl, ← BitVec.ofNat_add,
        (work_location current).2]
    obtain ⟨out, later, finish⟩ := ih (index + 1) (by omega) _ next
    exact ⟨out, .cons current.isLt head rfl later, by simpa only [Nat.add_assoc, Nat.add_comm 1 n] using finish⟩

end Crypto.X25519.Ladder.RISCV64
