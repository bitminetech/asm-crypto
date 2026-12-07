import Proofs.BlsFp2Sqrt.RISCVNormCalls
import Proofs.BlsFp2Sqrt.RISCVFlags

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_zero reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_length runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp2Inverse.RISCV64 (range_read Kept abiRegs keeping_run)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

def compareArgs (norm : Bool) : List Op :=
  [if norm then addImmediate 11 2 96#64 2 else move 11 2, addImmediate 12 2 48#64 2,
    addImmediate 13 0 6#64 2, addImmediate 15 0 0#64 2]

def compareEntry (norm : Bool) : Nat := if norm then 94 else 226

def compareOffset (norm : Bool) : Nat := if norm then 102 else 234

def compareLeft (norm : Bool) : Fin 4 := if norm then 2 else 0

private theorem compare_args_code (norm : Bool) :
    checkFragment riscvInstructions (compareEntry norm) (compareArgs norm) = true := by
  cases norm <;> decide +kernel

private theorem move_effect (s : CPU) (d r : Reg) :
    (move d r).step s = (s.advance 2).put d (s.reg r) := by
  change (s.advance 2).put d (s.reg 0 + s.reg r) = _
  rw [reg_zero]
  exact congrArg ((s.advance 2).put d) (BitVec.zero_add (s.reg r))

structure ComparePrepared (norm : Bool) (s out : CPU) : Prop where
  lhs : out.reg 11#5 = s.reg 2#5 + BitVec.ofNat 64 (48 * Fin.val (compareLeft norm))
  rhs : out.reg 12#5 = s.reg 2#5 + 48#64
  count : out.reg 13#5 = 6#64
  clear : out.reg 15#5 = 0#64
  pc : out.pc = s.pc+8#64
  memory : out.mem = s.mem
  stack : out.reg 2#5 = s.reg 2#5

private theorem compare_args_values (norm : Bool) (s : CPU) : ComparePrepared norm s (runDecoded (compareArgs norm) s) := by
  cases norm <;> constructor <;>
    simp (config := {decide := true}) only [compareArgs, if_true, Bool.false_eq_true, if_false, compareLeft,
      runDecoded, List.foldl_cons, List.foldl_nil, move_effect, step_addi, reg_put, reg_advance, reg_zero,
      pc_put, pc_advance, memory_put, memory_advance, BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc]
  all_goals first | rfl | exact (BitVec.add_zero _).symm

private theorem compare_arg_run {base : Addr} {c : Invocation base} {s : CPU} (norm : Bool)
    (ctx : Context c s) (pc : s.pc = base + BitVec.ofNat 64 (compareEntry norm)) :
    Replay riscvInstructions base s (observations (compareArgs norm) s) (runDecoded (compareArgs norm) s) :=
  fragment_replay (compare_args_code norm) pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper)
    (by cases norm <;> exact ⟨rfl, rfl, rfl, rfl, trivial⟩)

private theorem compare_arg_public (norm : Bool) {s t : CPU} (same : s.pc = t.pc) :
    observations (compareArgs norm) s = observations (compareArgs norm) t :=
  sized_phase_public (show sizedPhaseChecked 48 [] [] (compareArgs norm) = true by cases norm <;> decide +kernel)
    (by cases norm <;> decide +kernel) same (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)

private theorem compare_iter_kept (s : CPU) :
    Kept s (compareIteration s) := by
  have once : Kept s (runDecoded comparisonPacket s) := keeping_run (by decide +kernel)
  rw [comparisonPacket, run_append] at once
  exact once

theorem compare_kept (s : CPU) (n : Nat) : Kept s (compareMany n s) := by
  induction n generalizing s with
  | zero => intro _ _; rfl
  | succ _ ih => exact (compare_iter_kept s).trans (ih (compareIteration s))

private theorem compare_many_stack (s : CPU) (n : Nat) : (compareMany n s).reg 2#5 = s.reg 2#5 := by
  have each (u : CPU) : (compareIteration u).reg 2#5 = u.reg 2#5 := by
    have untouched : ∀ i ∈ comparisonPacket, i.registerTarget ≠ some 2#5 := by decide +kernel
    have result := Crypto.AES128CTR.RISCV64.run_keeps_register comparisonPacket u 2#5 untouched
    rw [comparisonPacket, run_append] at result
    exact result
  induction n generalizing s with
  | zero => rfl
  | succ _ ih => exact (ih (compareIteration s)).trans (each s)

private theorem work_address_of {base : Addr} {c : Invocation base} {s : CPU}
    (ptrs : Pointers c s) (j : Fin 4) :
    s.reg 2#5 + BitVec.ofNat 64 (48 * Fin.val j) = (slot c.cpu j).base :=
  pointer_address ptrs (.work j)

private theorem compare_words {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (j : Fin 4) :
    ∀ k < 6, (Crypto.RISCV64.Access.read ((slot c.cpu j).base+BitVec.ofNat 64 (8 * k)) .double).permitted s.mem = true := by
  intro k fits
  have w := slot_window c j
  have read := range_read w.extent w.aligned (fun p h => ctx.canRead p (c.readStack p (slot_inside c j h)))
  exact read (8*k) (by omega) (by change 8*k+8 ≤ 48; omega)

structure ComparedStage {base : Addr} (c : Invocation base) (norm : Bool) (before out : CPU) : Prop where
  pc : out.pc = base + BitVec.ofNat 64 (compareOffset norm + 16)
  context : Context c out
  pointers : Pointers c out
  memory : out.mem = before.mem
  equal : out.reg 15#5 = 0#64 ↔ workspace c.cpu before (compareLeft norm) = workspace c.cpu before 1
  preserved : Kept before out

set_option maxRecDepth 18000 in
theorem compare_stage {base : Addr} {c d : Invocation base} (same : SamePublic c d) (norm : Bool) {s t : CPU}
    (pcS : s.pc = base + BitVec.ofNat 64 (compareEntry norm))
    (pcT : t.pc = base + BitVec.ofNat 64 (compareEntry norm))
    (lhs : Pointers c s) (rhs : Pointers d t) (cs : Context c s) (ct : Context d t) :
    ∃ x y trace, trace.length = 52 ∧ Native c s trace x ∧ Native d t trace y ∧ ComparedStage c norm s x ∧ ComparedStage d norm t y := by
  let a := runDecoded (compareArgs norm) s
  let b := runDecoded (compareArgs norm) t
  have leadS := compare_arg_run norm cs pcS
  have leadT := compare_arg_run norm ct pcT
  have sameness := compare_arg_public norm (pcS.trans pcT.symm)
  have middle {k : Invocation base} {before : CPU}
      (pc : before.pc = base + BitVec.ofNat 64 (compareEntry norm)) (p : Pointers k before) (ctx : Context k before) :
      let ready := runDecoded (compareArgs norm) before
      ready.pc = base + BitVec.ofNat 64 (compareOffset norm) ∧ ready.reg 11#5 = (slot k.cpu (compareLeft norm)).base ∧
      ready.reg 12#5 = (slot k.cpu 1).base ∧ CompareReads ready 6 := by
    let ready := runDecoded (compareArgs norm) before
    have args := compare_args_values norm before
    have l := args.lhs.trans (work_address_of p (compareLeft norm))
    have r := args.rhs.trans (show before.reg 2#5+48#64 = (slot k.cpu 1).base from work_address_of p 1)
    have nxt : ready.pc = base + BitVec.ofNat 64 (compareOffset norm) := by
      rw [show ready.pc = _ from args.pc, pc, BitVec.add_assoc]
      cases norm <;> rfl
    have atLoop := ctx.advance (compare_arg_run norm ctx pc)
    refine ⟨nxt, l, r, ⟨?_, ?_⟩⟩
    · intro j h
      rw [l]
      exact compare_words atLoop _ j h
    · intro j h
      rw [r]
      exact compare_words atLoop _ j h
  obtain ⟨pcA, la, ra, readA⟩ := middle pcS lhs cs
  obtain ⟨pcB, lb, rb, readB⟩ := middle pcT rhs ct
  have site : compareOffset norm = 102 ∨ compareOffset norm = 234 := by cases norm <;> decide
  have qa := compare_args_values norm s
  have qb := compare_args_values norm t
  have headA := cs.advance leadS
  have headB := ct.advance leadT
  have tailA := compare_many_linked c headA.mapped 6 qa.count (by decide) readA _ site pcA
  have tailB := compare_many_linked d headB.mapped 6 qb.count (by decide) readB _ site pcB
  have sameArgs (j : Fin 4) : (slot c.cpu j).base = (slot d.cpu j).base :=
    congrArg Crypto.Baseline.Region.base (operand_public same (.work j))
  have common : compareTrace a.pc (a.reg 11#5) (a.reg 12#5) 6 = compareTrace b.pc (b.reg 11#5) (b.reg 12#5) 6 := by
    rw [pcA, pcB, la, lb, ra, rb, sameArgs, sameArgs]
  have finish {k : Invocation base} {before : CPU} (p : Pointers k before) (ctx : Context k before)
      (pc : before.pc = base + BitVec.ofNat 64 (compareEntry norm)) :
      let mid := runDecoded (compareArgs norm) before
      ComparedStage k norm before (compareMany 6 mid) := by
    let mid := runDecoded (compareArgs norm) before
    obtain ⟨atMid, l, r, read⟩ := middle pc p ctx
    have top := compare_args_values norm before
    have pre := ctx.advance (compare_arg_run norm ctx pc)
    have run := compare_many_linked k pre.mapped 6 top.count (by decide) read _ site atMid
    have effect := compare_many 6 mid top.count (by decide)
    have sameSP : (compareMany 6 mid).reg 2#5 = mid.reg 2#5 := by
      exact compare_many_stack mid 6
    have aKeep : Kept before mid := keeping_run (by cases norm <;> decide +kernel)
    have allKeep := aKeep.trans (compare_kept mid 6)
    have value := comparison_zero mid top.count top.clear
    rw [l, r, top.memory] at value
    refine ⟨?_, pre.advance run, ⟨sameSP.trans (top.stack.trans p.work),
      (allKeep 18 (by decide)).trans p.input, (allKeep 9 (by decide)).trans p.output,
      (allKeep 21 (by decide)).trans p.exponent⟩, effect.memory.trans top.memory, value, allKeep⟩
    rw [effect.finish, if_neg (by decide : (6 : Nat) ≠ 0), atMid, BitVec.add_assoc]
    exact congrArg (base + ·) (BitVec.ofNat_add (n := 64) (compareOffset norm) 16).symm
  have first : Native c s (observations (compareArgs norm) s) a :=
    .segment (i := .wrapper) cs.mapped cs.scopePermissions wrapper_sail leadS
  have second : Native d t (observations (compareArgs norm) t) b :=
    .segment (i := .wrapper) ct.mapped ct.scopePermissions wrapper_sail leadT
  have endS : Native c a _ _ := .segment (i := .wrapper) headA.mapped headA.scopePermissions wrapper_sail tailA
  have endT : Native d b _ _ := .segment (i := .wrapper) headB.mapped headB.scopePermissions wrapper_sail tailB
  rw [← sameness] at second
  rw [← common] at endT
  refine ⟨_, _, _, ?_, .append first endS, .append second endT, finish lhs cs pcS, finish rhs ct pcT⟩
  rw [List.length_append, observations_length]
  have fixed (pc lhs rhs : Addr) : (compareTrace pc lhs rhs 6).length = 48 := rfl
  rw [fixed]
  cases norm <;> rfl

end Crypto.BlsFp2Sqrt.RISCV64
