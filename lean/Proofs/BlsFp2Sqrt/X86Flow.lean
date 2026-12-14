import Proofs.BlsFp2Sqrt.X86ScalarWrapper

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpSqrt (from_toFp)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside)

def inputFp (s : Cpu) (j : Fin 2) :=
  toFp (readLimbs s.mem (coefficient s j).base).value

def childFrame (s : Cpu) : Region := Crypto.HMACSHA256.regionSlice (frame s) 0 1016

private theorem child_window {base : Val} (c : Invocation base) : (childFrame c.cpu).Valid :=
  Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c) (by change 0+1016 ≤ 1264; decide)

theorem child_part {base : Val} (c : Invocation base) (i n : Nat) (fits : i+n ≤ 1016) (p : Val)
    (held : (Crypto.HMACSHA256.regionSlice (frame c.cpu) i n).Contains p) : (childFrame c.cpu).Contains p := by
  have shape : Crypto.HMACSHA256.regionSlice (frame c.cpu) i n = Crypto.HMACSHA256.regionSlice (childFrame c.cpu) i n := by
    change (⟨(frame c.cpu).base+BitVec.ofNat 64 i,n⟩ : Region) = ⟨(frame c.cpu).base+0#64+BitVec.ofNat 64 i,n⟩
    rw [BitVec.add_zero]
  exact regionSlice_inside _ _ _ (child_window c) fits p (shape ▸ held)

structure BodyMemory {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  input : ∀ p, (inputArea c.cpu).Contains p → s.mem.read p = c.cpu.mem.read p
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → (∀ i : Fin 4, ¬(slot c.cpu i).Contains p) →
    s.mem.read p = (execute capture c.cpu).mem.read p

theorem BodyMemory.captured {base : Val} (c : Invocation base) : BodyMemory c (execute capture c.cpu) :=
  ⟨fun p held => captured_outside c p (fun h => c.stackInput p ⟨h,held⟩), fun _ _ _ => rfl⟩

theorem input_at {base : Val} {c : Invocation base} {s : Cpu} (input : BodyMemory c s) (j : Fin 2) :
    (readLimbs s.mem (coefficient c.cpu j).base).value = fromFp (inputFp c.cpu j) := by
  have equal := limbs_kept c.cpu.mem s.mem (coefficient c.cpu j) (coefficient_valid c j)
    (by change 48 ≤ 48; decide) (fun p h => input.input p (coefficient_inside c j p h))
  have bounded : (readLimbs c.cpu.mem (coefficient c.cpu j).base).value < modulus := by
    fin_cases j
    · change (readLimbs c.cpu.mem ((inputArea c.cpu).base+0#64)).value < modulus
      rw [BitVec.add_zero]
      exact c.canonicalInput.1
    · exact c.canonicalInput.2
  rw [equal, inputFp, from_toFp _ bounded]

theorem distinct_slots {base : Val} (c : Invocation base) {i j : Fin 4} (ne : i ≠ j) :
    (slot c.cpu i).Disjoint (slot c.cpu j) := by
  have different : Fin.val i ≠ Fin.val j := fun h => ne (Fin.eq_of_val_eq h)
  by_cases ordered : Fin.val i < Fin.val j
  · exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1016 + 48 * Fin.val i + 48 ≤ 1016 + 48 * Fin.val j; omega)
      (by have := j.isLt; change 1016 + 48 * Fin.val j + 48 ≤ 1264; omega)
  · intro p ⟨first, second⟩
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1016 + 48 * Fin.val j + 48 ≤ 1016 + 48 * Fin.val i; omega)
      (by have := i.isLt; change 1016 + 48 * Fin.val i + 48 ≤ 1264; omega)
      p ⟨second, first⟩

theorem keep_workspace {base : Val} {c : Invocation base} {s t : Cpu} (j : Fin 4)
    (agree : ∀ p, (slot c.cpu j).Contains p → t.mem.read p = s.mem.read p) :
    workspace c.cpu t j = workspace c.cpu s j :=
  congrArg Crypto.BlsFpNeg.Words.value (limbs_kept _ _ _ (slot_valid c j) (by change 48 ≤ 48; decide) agree)

theorem ScalarUpdated.input {base : Val} {c : Invocation base} {i : Site} {s t : Cpu} {v : Nat}
    (done : ScalarUpdated c i s t v) (input : BodyMemory c s) : BodyMemory c t := by
  refine ⟨?_,?_⟩
  · intro p held
    have spill : ¬(ScalarStack c.cpu).Contains p := fun h => c.stackInput p ⟨
      regionSlice_inside _ _ _ (frame_valid c) (by change 952+64 ≤ 1264; decide) p h, held⟩
    exact (done.frame p spill (fun h => c.stackInput p ⟨slot_inside c _ p h, held⟩)).trans (input.input p held)
  · intro p child slots
    exact (done.frame p (fun h => child (child_part c 952 64 (by decide) p h)) (slots _)).trans
      (input.frame p child slots)

theorem ScalarUpdated.slot {base : Val} {c : Invocation base} {i : Site} {s t : Cpu} {v : Nat}
    (done : ScalarUpdated c i s t v) (j : Fin 4) (other : destination i ≠ j) :
    workspace c.cpu t j = workspace c.cpu s j :=
  keep_workspace j (fun p held => done.frame p
    (fun h => regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 952 + 64 ≤ 1016 + 48 * Fin.val j; omega)
      (by have := j.isLt; change 1016 + 48 * Fin.val j + 48 ≤ 1264; omega) p ⟨h, held⟩)
    (fun h => distinct_slots c other p ⟨h, held⟩))

theorem PowerUpdated.input {base : Val} {c : Invocation base} {i : Site} {j : Fin 4} {s t : Cpu}
    (done : PowerUpdated c i j s t) (input : BodyMemory c s) : BodyMemory c t := by
  refine ⟨?_,?_⟩
  · intro p held
    have spill : ¬(powerFrame c.cpu).Contains p := fun h => c.stackInput p ⟨
      regionSlice_inside _ _ _ (frame_valid c) (by change 72+936 ≤ 1264; decide) p h, held⟩
    exact (done.frame p spill (fun h => c.stackInput p ⟨return_inside c p h, held⟩)
      (fun h => c.stackInput p ⟨slot_inside c _ p h, held⟩)).trans (input.input p held)
  · intro p child slots
    exact (done.frame p (fun h => child (child_part c 72 936 (by decide) p h))
      (fun h => child (child_part c 1008 8 (by decide) p h)) (slots _)).trans (input.frame p child slots)

theorem PowerUpdated.slot {base : Val} {c : Invocation base} {i : Site} {j : Fin 4} {s t : Cpu}
    (done : PowerUpdated c i j s t) (k : Fin 4) (other : j ≠ k) :
    workspace c.cpu t k = workspace c.cpu s k :=
  keep_workspace k (fun p held => done.frame p
    (fun h => regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 72 + 936 ≤ 1016 + 48 * Fin.val k; omega)
      (by have := k.isLt; change 1016 + 48 * Fin.val k + 48 ≤ 1264; omega) p ⟨h, held⟩)
    (fun h => return_apart c k p ⟨h, held⟩) (fun h => distinct_slots c other p ⟨h, held⟩))

end Crypto.BlsFp2Sqrt.X86_64
