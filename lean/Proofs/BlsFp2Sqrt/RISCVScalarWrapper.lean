import Proofs.BlsFp2Sqrt.RISCVNormFlag

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.BlsFp2Inverse.RISCV64 (mulCode multiply_kept)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Inverse.RISCV64 (Kept abiRegs keeping_run)
open Crypto.AES128CTR.RISCV64 (run_append)

theorem invoke_kept (i : Site) (s : CPU) : Kept s (entered i s) := by
  have before : Kept s (Crypto.AES128CTR.RISCV64.runDecoded (invokeCode i) s) :=
    keeping_run (by fin_cases i <;> decide +kernel)
  rw [invokeCode, run_append] at before
  exact before

structure ScalarUpdated {base : Addr} (c : Invocation base) (i : Site) (before out : CPU) (value : Nat) : Prop where
  result : workspace c.cpu out (destination i) = value
  pc : out.pc = resume i base
  pointers : Pointers c out
  context : Context c out
  kept : Kept before out
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → ¬(slot c.cpu (destination i)).Contains p →
    out.mem.cells p = before.mem.cells p

theorem full_update {base : Addr} {c : Invocation base} {i : Site} {s out : CPU} {value : Nat}
    (entry : AtCall c i s) (done : ScalarResult c i (entered i s) out value) (ctx : Context c out) :
    ScalarUpdated c i s out value := by
  have prep := enter_effect c i s entry.pc entry.pointers
  exact ⟨done.numerical, done.pc, done.pointers, ctx, (invoke_kept i s).trans done.kept,
    fun p child writes => (done.frame p child writes).trans (congrArg (fun m : Arm64.Memory => m.cells p) prep.memory)⟩

theorem multiply_wrapper {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {i : Site} (kind : (site i).routine = .multiply) {s t : CPU} (a : AtCall c i s) (b : AtCall d i t)
    (rightS : scalarRight c i s < modulus) (rightT : scalarRight d i t < modulus) :
    ∃ x y events, events.length = (invokeCode i).length + mulCode.length ∧
      Native c s events x ∧ Native d t events y ∧
      ScalarUpdated c i s x (BlsFpMul.referenceValue (scalarLeft c i s) (scalarRight c i s)) ∧
      ScalarUpdated d i t y (BlsFpMul.referenceValue (scalarLeft d i t) (scalarRight d i t)) := by
  obtain ⟨x, y, events, bound, first, last, ctxA, ctxB, one, two⟩ := paired_multiply same kind a b rightS rightT
  exact ⟨x, y, events, bound, first, last, full_update a one ctxA, full_update b two ctxB⟩

theorem addition_wrapper {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {i : Site} (kind : (site i).routine = .addition) {s t : CPU} (a : AtCall c i s) (b : AtCall d i t)
    (ls : scalarLeft c i s < modulus) (rs : scalarRight c i s < modulus)
    (lt : scalarLeft d i t < modulus) (rt : scalarRight d i t < modulus) :
    ∃ x y events, events.length = (invokeCode i).length + BlsFpAdd.RISCV64.Standard.fullCode.length ∧
      Native c s events x ∧ Native d t events y ∧
      ScalarUpdated c i s x ((scalarLeft c i s + scalarRight c i s) % modulus) ∧
      ScalarUpdated d i t y ((scalarLeft d i t + scalarRight d i t) % modulus) := by
  obtain ⟨x, y, events, bound, first, last, ctxA, ctxB, one, two⟩ := paired_addition same kind a b ls rs lt rt
  exact ⟨x, y, events, bound, first, last, full_update a one ctxA, full_update b two ctxB⟩

theorem ScalarUpdated.next {base : Addr} {c : Invocation base} {i j : Site} {s out : CPU} {value : Nat}
    (u : ScalarUpdated c i s out value) (pc : (site i).offset+4 = (site j).start) : AtCall c j out := by
  refine ⟨?_, u.pointers, u.context⟩
  rw [u.pc, resume, pc]

theorem ScalarUpdated.input {base : Addr} {c : Invocation base} {i : Site} {s out : CPU} {v : Nat}
    (u : ScalarUpdated c i s out v) (input : BodyMemory c s) : BodyMemory c out :=
  ⟨fun p held => (u.frame p (fun h => c.stackInput p ⟨child_inside c p h, held⟩)
    (fun h => c.stackInput p ⟨slot_inside c _ h, held⟩)).trans (input.input p held),
    fun p child slots => (u.frame p child (slots _)).trans (input.frame p child slots)⟩

theorem ScalarUpdated.slot {base : Addr} {c : Invocation base} {i : Site} {s out : CPU} {v : Nat}
    (u : ScalarUpdated c i s out v) (j : Fin 4) (other : destination i ≠ j) :
    workspace c.cpu out j = workspace c.cpu s j :=
  keep_workspace j (fun p h => u.frame p (fun first => child_disjoint_slot c j p ⟨first, h⟩)
    (fun second => distinct_slots c other p ⟨second, h⟩))

end Crypto.BlsFp2Sqrt.RISCV64
