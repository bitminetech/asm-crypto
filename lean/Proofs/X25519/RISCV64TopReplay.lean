import Proofs.X25519.RISCV64LeafReplay
import Proofs.X25519.RISCV64PreparedFrame

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt sail_head_fetch)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

def checkFragment : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength instructions) &&
      (tail.isEmpty || op.linear) && checkFragment (off + op.width) tail

def accessGrants : List Op → CPU → Prop
  | [], _ => True
  | op :: tail, s =>
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧ accessGrants tail (op.step s)

def symbolicTrace (ops : List Op) (s : CPU) : List (List Access) :=
  match ops with
  | [] => []
  | op :: tail => op.accesses s :: symbolicTrace tail (op.step s)

theorem access_head (op : Op) (s : CPU) :
    op.accesses s = Access.fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op
  · next core =>
    cases core
    · next leaf =>
      cases leaf with
      | core k =>
        cases k with
        | core inner => cases inner <;> rfl
        | addImmediateWord => rfl
      | mul | sltu => rfl
    all_goals rfl
  · rfl

theorem code_retained {op : Op} {s : CPU} {base : Addr} (code : CodeGrants instructions base s) :
    CodeGrants instructions base (op.step s) := by
  refine ⟨code.align, ?_⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j pos
  rw [op.permissions]
  exact (allPerm_true_iff _ _ _ _).mp code.executable j pos

theorem top_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (code : CodeGrants instructions base s)
    (data : accessGrants ops s) :
    NativePath base s (symbolicTrace ops s) (run ops s) := by
  induction ops generalizing off s with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, parity, inside⟩, flow⟩, remaining⟩ := checked
    obtain ⟨site⟩ := parsed_site parsed
    have fetch := executableAt code off op.width pc parity inside
    have even : s.pc.toNat % 2 = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp fetch).1
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [access_head op s]
      exact Bool.and_eq_true_iff.mpr ⟨fetch, data.1⟩
    cases tail with
    | nil => exact .step (image := .top) site pc even grants (.nil _)
    | cons upcoming later =>
      have straight : op.linear = true := by simpa only [List.isEmpty_cons, Bool.false_or] using flow
      have place := op.linear_pc straight s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at place
      exact .step (image := .top) site pc even grants (ih remaining place (code_retained code) data.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
private theorem call_prefix (i : Fin 24) :
    checkFragment (prepareOffset i) (prepare (argumentsAt i) ++ [callOp i]) = true := by
  have checked : ∀ i : Fin 24,
      checkFragment (prepareOffset i) (prepare (argumentsAt i) ++ [callOp i]) = true := by decide +kernel
  exact checked i

private theorem call_no_memory (a : Arguments) (op : Op)
    (h : op ∈ prepare a) (s : CPU) : (op.accesses s).drop 1 = [] := by
  unfold prepare at h
  rcases List.mem_append.mp h with plan | tail
  · split at plan
    · rw [List.mem_reverse] at plan
      obtain ⟨⟨slot, index⟩, _, rfl⟩ := List.mem_map.mp plan
      rfl
    · obtain ⟨⟨slot, index⟩, _, rfl⟩ := List.mem_map.mp plan
      rfl
  · by_cases mask : a.swapMask = true
    · have same : op = setupMask := by simpa only [if_pos mask, List.mem_singleton] using tail
      subst op
      rfl
    · simp [mask] at tail

theorem pure_operands {ops : List Op} {s : CPU}
    (pure : ∀ i ∈ ops, ∀ cpu, (i.accesses cpu).drop 1 = []) : accessGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons head tail ih =>
    exact ⟨by simp only [pure _ List.mem_cons_self s, List.all_nil],
      ih (fun i h => pure i (List.mem_cons_of_mem _ h))⟩

theorem top_native_call {base : Addr} {s : CPU} (i : Fin 24)
    (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i)) (code : CodeGrants instructions base s) :
    NativePath base s (symbolicTrace (prepare (argumentsAt i) ++ [callOp i]) s) (called i s) := by
  have pure : ∀ op ∈ prepare (argumentsAt i) ++ [callOp i], ∀ cpu, (op.accesses cpu).drop 1 = [] := by
    intro op seen cpu
    rcases List.mem_append.mp seen with prep | atCall
    · exact call_no_memory _ _ prep cpu
    · obtain rfl := List.mem_singleton.mp atCall
      rfl
  have native := top_fragment (call_prefix i) pc code (pure_operands pure)
  simpa only [run, List.foldl_append, List.foldl_cons, List.foldl_nil, called, prepared] using native

theorem pure_trace_agrees {s t : CPU} {ops : List Op} {off : Nat}
    (checked : checkFragment off ops = true) (pc : s.pc = t.pc)
    (pure : ∀ op ∈ ops, ∀ cpu, (op.accesses cpu).drop 1 = []) :
    symbolicTrace ops s = symbolicTrace ops t := by
  induction ops generalizing s t off with
  | nil => rfl
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    have first : op.accesses s = op.accesses t := by
      rw [access_head op s, access_head op t, pc, pure _ List.mem_cons_self s, pure _ List.mem_cons_self t]
    cases tail with
    | nil => exact congrArg (· :: []) first
    | cons next rest =>
      have straight : op.linear = true := by simpa only [List.isEmpty_cons, Bool.false_or] using checked.1.2
      have soon : (op.step s).pc = (op.step t).pc := by rw [op.linear_pc straight s, op.linear_pc straight t, pc]
      exact congrArg₂ List.cons first (ih checked.2 soon (fun op hit => pure _ (List.mem_cons_of_mem _ hit)))

theorem call_trace_agrees (i : Fin 24) {s t : CPU} (pc : s.pc = t.pc) :
    symbolicTrace (prepare (argumentsAt i) ++ [callOp i]) s =
      symbolicTrace (prepare (argumentsAt i) ++ [callOp i]) t := by
  apply pure_trace_agrees (call_prefix i) pc
  intro op seen cpu
  rcases List.mem_append.mp seen with prep | call
  · exact call_no_memory _ _ prep cpu
  · obtain rfl := List.mem_singleton.mp call
    rfl

end Crypto.X25519.Ladder.RISCV64
