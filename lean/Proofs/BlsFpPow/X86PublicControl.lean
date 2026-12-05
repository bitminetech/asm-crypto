import Proofs.BlsFpPow.X86PublicBasics

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.X86_64 (linear)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (localAccesses operationChecked execute_append execute_live_before)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe linear_address)

theorem pure_branch_observation (ops : List Instr) (branch : Instr) {s t : Cpu}
    (shape : ops.all (fun op => operationChecked op.op && linear op) = true)
    (pure : ∀ op ∈ ops, ∀ state, localAccesses state op = some [])
    (jump : ∀ state, localAccesses state branch = some [])
    (pc : s.rip = t.rip) (left : (execute (ops ++ [branch]) s).ms = none)
    (right : (execute (ops ++ [branch]) t).ms = none) :
    publicEvents (ops ++ [branch]) s = publicEvents (ops ++ [branch]) t := by
  have ready (u : Cpu) (live : (execute (ops ++ [branch]) u).ms = none) : (execute ops u).ms = none := by
    rw [execute_append] at live
    exact execute_live_before _ _ live
  have liveS := ready s left
  have liveT := ready t right
  have after : (execute ops s).rip = (execute ops t).rip := by
    rw [linear_address _ _ shape liveS, linear_address _ _ shape liveT, pc]
  rw [publicEvents_append, publicEvents_append, pure_observe pure shape pc liveS liveT]
  simp only [publicEvents, jump, Option.getD_some, after]

theorem latch_public (site : LatchSite) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute site.code s).ms = none) (liveT : (execute site.code t).ms = none) :
    publicEvents site.code s = publicEvents site.code t := by
  apply pure_branch_observation [Crypto.Poly1305.X86_64.subtractSmall .r12 1#64] site.branch
    (by decide +kernel) _ _ pc liveS liveT
  · intro op h state
    obtain rfl := List.mem_singleton.mp h
    rfl
  · cases site <;> intro state <;> rfl

theorem table_latch_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute tableLatch s).ms = none) (liveT : (execute tableLatch t).ms = none) :
    publicEvents tableLatch s = publicEvents tableLatch t := by
  apply pure_branch_observation [incrementCursor, incrementIndex, compareLimit] branchTable
    (by decide +kernel) _ _ pc liveS liveT
  · intro op h state
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  · intro state
    rfl

theorem table_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute tableArgs s).ms = none) (liveT : (execute tableArgs t).ms = none) :
    publicEvents tableArgs s = publicEvents tableArgs t := by
  apply pure_observe _ (by decide +kernel) pc liveS liveT
  intro op h state
  simp only [tableArgs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem square_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute squareArgs s).ms = none) (liveT : (execute squareArgs t).ms = none) :
    publicEvents squareArgs s = publicEvents squareArgs t := by
  apply pure_observe _ (by decide +kernel) pc liveS liveT
  intro op h state
  simp only [squareArgs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem multiply_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute multiplyPointers s).ms = none) (liveT : (execute multiplyPointers t).ms = none) :
    publicEvents multiplyPointers s = publicEvents multiplyPointers t := by
  apply pure_observe _ (by decide +kernel) pc liveS liveT
  intro op h state
  simp only [multiplyPointers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem leading_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute leadingPointers s).ms = none) (liveT : (execute leadingPointers t).ms = none) :
    publicEvents leadingPointers s = publicEvents leadingPointers t := by
  apply pure_observe _ (by decide +kernel) pc liveS liveT
  intro op h state
  simp only [leadingPointers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

end Crypto.BlsFpPow.X86_64
