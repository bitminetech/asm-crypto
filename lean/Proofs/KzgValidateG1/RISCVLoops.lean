import Proofs.KzgValidateG1.RISCVInfinityPlans

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (Region)

def repetitions (body : List Operation) : Nat → CPU → CPU
  | 0 => id
  | i+1 => fun s => run body (repetitions body i s)

def copyTracePrefix (base src dst : Addr) (y : Bool) (n : Nat) : List Event :=
  (List.range n).flatMap (fun i =>
    copyLoopTrace base y (src + BitVec.ofNat 64 (8 * i)) (dst + BitVec.ofNat 64 (8 * i)))

def zeroTracePrefix (base dst : Addr) (n : Nat) : List Event :=
  (List.range n).flatMap (fun i => zeroLoopTrace base (dst + BitVec.ofNat 64 (8 * i)))

structure Stable (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 18#5 = s.reg 18#5
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5

theorem Stable.trans {s t u : CPU} (x : Stable s t) (y : Stable t u) : Stable s u :=
  ⟨y.stack.trans x.stack, y.output.trans x.output, y.gp.trans x.gp, y.tp.trans x.tp⟩

structure Progress (s t : CPU) (n width : Nat) : Prop where
  pc : t.pc = s.pc + (if n = 6 then BitVec.ofNat 64 width else 0#64)
  dest : t.reg 30#5 = s.reg 30#5 + BitVec.ofNat 64 (8 * n)
  count : t.reg 7#5 = BitVec.ofNat 64 (6 - n)
  stable : Stable s t

theorem progress_pc {s t u : CPU} {i w : Nat} (range : i + 1 ≤ 6)
    (earlier : t.pc = s.pc + (if i = 6 then BitVec.ofNat 64 w else 0#64))
    (count : t.reg 7#5 = BitVec.ofNat 64 (6 - i))
    (next : u.pc = t.pc + (if t.reg 7#5 = 1#64 then BitVec.ofNat 64 w else 0#64)) :
    u.pc = s.pc + (if i+1 = 6 then BitVec.ofNat 64 w else 0#64) := by
  have notYet : i ≠ 6 := by omega
  have limit : 6 - i < 2^64 := by omega
  have one : t.reg 7#5 = 1#64 ↔ i+1 = 6 := by
    rw [count, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
    change 6 - i = 1 ↔ _
    omega
  rw [next, earlier, if_neg notYet, BitVec.add_zero]
  simp only [one]

theorem progress_count {t u : CPU} {i : Nat} (range : i+1 ≤ 6)
    (before : t.reg 7#5 = BitVec.ofNat 64 (6 - i)) (after : u.reg 7#5 = t.reg 7#5 - 1#64) :
    u.reg 7#5 = BitVec.ofNat 64 (6 - (i+1)) := by
  rw [after, before]
  have step : 6 - i = 6 - (i+1) + 1 := by omega
  rw [step, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem literal_word_kept {base : Addr} {s t u : CPU} {e : List Event} (r : Resources base s)
    (plan : Plan base (scopeAt base s) t e u) (off : Nat) (fits : off + 8 ≤ 48) :
    u.mem.read64 (oneBase base + BitVec.ofNat 64 off) = t.mem.read64 (oneBase base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply plan.frame
  intro wrote
  refine r.separated _ wrote (.inl (.inr ?_))
  exact caller_region_contains_offset (literalArea base) r.literalValid _ (by change off + j.val < 48; have := j.isLt; omega)

theorem copy_prefix {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (y : Bool) (pc : t.pc = base + BitVec.ofNat 64 (copyLoopOffset y))
    (src : t.reg 29#5 = oneBase base) {dst : Nat} (ptr : t.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 dst)
    (align : dst % 8 = 0) (fits : dst + 48 ≤ 144) (count : t.reg 7#5 = 6#64) (i : Nat) (bound : i ≤ 6) :
    let u := repetitions copyIteration i t
    Plan base (scopeAt base s) t (copyTracePrefix base (oneBase base) (t.reg 30#5) y i) u ∧
      Progress t u i 18 ∧ u.reg 29#5 = oneBase base + BitVec.ofNat 64 (8 * i) ∧
      u.mem = writeWords t.mem (t.reg 30#5)
        (fun j => t.mem.read64 (oneBase base + BitVec.ofNat 64 (8 * j))) i := by
  induction i with
  | zero =>
    refine ⟨.nil _, ⟨?_, ?_, count, ⟨rfl,rfl,rfl,rfl⟩⟩, ?_, rfl⟩
    · simp [repetitions]
    · simp [repetitions]
    · simpa using src
  | succ i ih =>
    let u := repetitions copyIteration i t
    let v := run copyIteration u
    obtain ⟨plan, prog, addr, mem⟩ := ih (by omega)
    change Plan base (scopeAt base s) t _ u at plan
    change Progress t u i 18 at prog
    change u.reg 29#5 = _ at addr
    change u.mem = _ at mem
    have notYet : i ≠ 6 := by omega
    have nextPC : u.pc = base + BitVec.ofNat 64 (copyLoopOffset y) := by
      rw [prog.pc, if_neg notYet, BitVec.add_zero, pc]
    have dstHere : u.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 (dst + 8 * i) := by
      rw [prog.dest, ptr, BitVec.add_assoc, BitVec.ofNat_add]
    have leg := copy_step_plan (ready.planned plan) y nextPC ⟨addr,dstHere⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have actual : CopyIteration u v := copy_iteration u
    have stable : Stable u v := ⟨actual.kept _ (by decide) (by decide) (by decide) (by decide),
      actual.kept _ (by decide) (by decide) (by decide) (by decide),
      actual.kept _ (by decide) (by decide) (by decide) (by decide),
      actual.kept _ (by decide) (by decide) (by decide) (by decide)⟩
    have safeRead := literal_word_kept r plan (8 * i) (by omega)
    change Plan base (scopeAt base s) t _ v ∧ Progress t v (i+1) 18 ∧ _ ∧ _
    refine ⟨?_, ⟨?_, ?_, progress_count bound prog.count actual.remain, prog.stable.trans stable⟩, ?_, ?_⟩
    · simp only [copyTracePrefix, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← addr, ← prog.dest]
      exact plan.append leg
    · exact progress_pc (w := 18) bound prog.pc prog.count actual.pc
    · rw [actual.dest, prog.dest, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · change v.reg 29#5 = _
      rw [actual.source, addr, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · change v.mem = writeWords _ _ _ (i+1)
      rw [actual.memory, addr, safeRead, prog.dest, mem, writeWords]

theorem zero_prefix {base : Addr} {s t : CPU} {r : Resources base s} (ready : Ready r t)
    (pc : t.pc = base + 184#64) {dst : Nat} (ptr : t.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 dst)
    (align : dst % 8 = 0) (fits : dst + 48 ≤ 144) (count : t.reg 7#5 = 6#64) (i : Nat) (bound : i ≤ 6) :
    let u := repetitions zeroIteration i t
    Plan base (scopeAt base s) t (zeroTracePrefix base (t.reg 30#5) i) u ∧
      Progress t u i 12 ∧ u.mem = writeWords t.mem (t.reg 30#5) (fun _ => 0#64) i := by
  induction i with
  | zero =>
    refine ⟨.nil _, ⟨?_, ?_, count, ⟨rfl,rfl,rfl,rfl⟩⟩, rfl⟩
    · simp [repetitions]
    · simp [repetitions]
  | succ i ih =>
    let u := repetitions zeroIteration i t
    let v := run zeroIteration u
    obtain ⟨plan, prog, mem⟩ := ih (by omega)
    change Plan base (scopeAt base s) t _ u at plan
    change Progress t u i 12 at prog
    change u.mem = _ at mem
    have notYet : i ≠ 6 := by omega
    have nextPC : u.pc = base + 184#64 := by
      rw [prog.pc, if_neg notYet, BitVec.add_zero, pc]
    have dstHere : u.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 (dst + 8 * i) := by
      rw [prog.dest, ptr, BitVec.add_assoc, BitVec.ofNat_add]
    have leg := zero_step_plan (ready.planned plan) nextPC dstHere (by omega) (by omega)
    have actual : ZeroIteration u v := zero_iteration u
    have stable : Stable u v := ⟨actual.kept _ (by decide) (by decide), actual.kept _ (by decide) (by decide),
      actual.kept _ (by decide) (by decide), actual.kept _ (by decide) (by decide)⟩
    change Plan base (scopeAt base s) t _ v ∧ Progress t v (i+1) 12 ∧ _
    refine ⟨?_, ⟨?_, ?_, progress_count bound prog.count actual.remain, prog.stable.trans stable⟩, ?_⟩
    · simp only [zeroTracePrefix, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← prog.dest]
      exact plan.append leg
    · exact progress_pc (w := 12) bound prog.pc prog.count actual.pc
    · rw [actual.dest, prog.dest, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    · change v.mem = writeWords _ _ _ (i+1)
      rw [actual.memory, prog.dest, mem, writeWords]

end Crypto.KzgValidateG1.RISCV64
