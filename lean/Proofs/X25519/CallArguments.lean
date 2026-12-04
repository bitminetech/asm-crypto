import Models.X25519LadderImage
import Proofs.X25519.LadderSchedule

namespace Crypto.X25519.Ladder

structure Arguments where
  routine : Routine
  localSlots : List Slot
  swapMask : Bool

def workArguments : Work → Arguments
  | .add dest left right => ⟨.add, [dest, left, right], false⟩
  | .sub dest left right => ⟨.sub, [dest, left, right], false⟩
  | .mul dest left right => ⟨.mul, [dest, left, right], false⟩
  | .scale dest input => ⟨.mulA24, [dest, input], false⟩

def swapArguments : List Arguments :=
  [⟨.cswap, [.x2, .x3], true⟩, ⟨.cswap, [.z2, .z3], true⟩]

def argumentPlan : List Arguments :=
  swapArguments ++ workSchedule.map workArguments ++ swapArguments ++
    [⟨.invert, [.temp, .z2], false⟩, workArguments (.mul .temp .x2 .temp)]

theorem argument_count : argumentPlan.length = 24 := by decide +kernel

def argumentsAt (site : Fin 24) : Arguments :=
  argumentPlan[site.val]'(by simpa only [argument_count] using site.isLt)

inductive ArgumentShape : Arguments → Prop where
  | two {routine : Routine} (first second : Slot) : ArgumentShape ⟨routine, [first, second], false⟩
  | three {routine : Routine} (first second third : Slot) : ArgumentShape ⟨routine, [first, second, third], false⟩
  | swap (first second : Slot) : ArgumentShape ⟨.cswap, [first, second], true⟩

private theorem work_shape (job : Work) : ArgumentShape (workArguments job) := by
  cases job
  case scale dest input => exact .two dest input
  all_goals exact .three _ _ _

theorem arguments_shape (i : Fin 24) : ArgumentShape (argumentsAt i) := by
  have inPlan : argumentsAt i ∈ argumentPlan := List.getElem_mem _
  simp only [argumentPlan, List.mem_append, List.mem_map] at inPlan
  rcases inPlan with ((first | ⟨job, _, selected⟩) | second) | final
  · simp only [swapArguments, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with h | h
    · rw [h]; exact .swap _ _
    · rw [h]; exact .swap _ _
  · rw [← selected]
    exact work_shape job
  · simp only [swapArguments, List.mem_cons, List.not_mem_nil, or_false] at second
    rcases second with h | h
    · rw [h]; exact .swap _ _
    · rw [h]; exact .swap _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at final
    rcases final with h | h
    · rw [h]; exact .two _ _
    · rw [h]; exact work_shape _

end Crypto.X25519.Ladder
