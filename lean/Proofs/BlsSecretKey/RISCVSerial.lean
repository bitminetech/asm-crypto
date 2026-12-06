import Proofs.BlsSecretKey.RISCVEntry

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs)
open Crypto.Kzg.FrFromDigest (digestWords)

def path (accepted : Bool) : List Op := prefixCode ++ if accepted then success else failure

structure SerialResult (s out : CPU) (accepted : Bool) : Prop where
  branchTarget : (execute prefixCode s).pc = s.pc + (if accepted then 410#64 else 422#64)
  status : out.reg 10#5 = if accepted then 0#64 else 4#64
  returns : out.pc = s.reg 1#5 &&& 18446744073709551614#64
  memory : out.mem = if accepted then
    writeLimbs s.mem (s.reg 11#5) (digestWords s.mem (s.reg 10#5)) else s.mem
  saved : ∀ r ∈ ([2, 8, 9] ++ List.range' 18 10 : List Nat), out.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)

private theorem saved_path (accepted : Bool) (r : Nat)
    (member : r ∈ ([2, 8, 9] ++ List.range' 18 10 : List Nat)) :
    (path accepted).all (fun op => !(op.target == some (BitVec.ofNat 5 r))) = true := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'] at member
  rcases member with (rfl | rfl | rfl) | interval
  all_goals first | cases accepted <;> decide +kernel | skip
  obtain ⟨index, inRange, equality⟩ := interval
  have bound : r < 28 := by omega
  let n : Fin 28 := ⟨r, bound⟩
  have checked : ∀ (b : Bool) (i : Fin 28), 18 ≤ i.val →
      (path b).all (fun op => !(op.target == some (BitVec.ofNat 5 i.val))) = true := by
    decide +kernel
  exact checked accepted n (by change 18 ≤ r; omega)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4200000 in
theorem serial (s : CPU) (linked : validModulus s)
    (takesSuccess : Bool) (valid : takesSuccess = true ↔ validKey s) :
    SerialResult s (execute (path takesSuccess) s) takesSuccess := by
  have facts := decision s linked
  have frame := fun r member => keeps s (BitVec.ofNat 5 r) (saved_path takesSuccess r member)
  unfold path at frame ⊢
  rw [execute_append] at frame ⊢
  generalize result : execute prefixCode s = ready at facts frame ⊢
  have branch : ready.pc = s.pc + (if takesSuccess then 410#64 else 422#64) := by
    rw [facts.position]
    cases takesSuccess
    · have reject : ¬ validKey s := by simpa using valid.mpr
      simp [reject]
    · have accept := valid.mp rfl
      simp [accept]
  cases takesSuccess
  · change SerialResult s (execute failure ready) false
    have expected := failure_effect ready
    refine ⟨?_, ?_, ?_, ?_, frame⟩
    · rw [result]
      exact branch
    · simp (config := {decide := true}) [expected, rejected, accepted, CPU.reg, CPU.put]
    · rw [expected]
      exact congrArg (· &&& 18446744073709551614#64) facts.link
    · rw [expected]
      exact facts.memory
  · change SerialResult s (execute success ready) true
    have expected := success_effect ready
    refine ⟨?_, ?_, ?_, ?_, frame⟩
    · rw [result]
      exact branch
    · simp (config := {decide := true}) [expected, rejected, accepted, CPU.reg, CPU.put]
    · rw [expected]
      exact congrArg (· &&& 18446744073709551614#64) facts.link
    · rw [expected]
      change writeLimbs ready.mem (ready.reg 11#5) (inputValues ready) = _
      rw [facts.memory, facts.result, facts.input, if_pos rfl]

end Crypto.BlsSecretKey.RISCV64
