import Proofs.BlsFp2MulNrStandard.RISCVRun

namespace Crypto.BlsFp2MulNrStandard.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsFpSub.RISCV64.Standard (EntryPublic entry_public fullCode)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  a : (left s).base = (left t).base
  b : (right s).base = (right t).base
  out : (destination s).base = (destination t).base

private theorem quiet (s t : CPU) : ∀ r ∈ ([] : List Reg) ++ [], s.reg r = t.reg r := by simp

private theorem sameStack {s t : CPU} (eq : s.reg 2#5 = t.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), s.reg r = t.reg r := by
  intro r member
  have id : r = 2#5 := by simpa using member
  simpa only [id] using eq

theorem child_public {s t x y : CPU} {hi : Bool} (p : Ready s hi x) (q : Ready t hi y)
    (same : SamePublic s t) : EntryPublic x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p.pc, q.pc, same.pc]
  · simp only [p.a, q.a, lane, Crypto.HMACSHA256.regionSlice, same.a]
  · simp only [p.b, q.b, lane, Crypto.HMACSHA256.regionSlice, same.b]
  · simp only [p.out, q.out, lane, Crypto.HMACSHA256.regionSlice, same.out]
  · rw [p.link, q.link, same.pc]
  · simp only [p.sp, q.sp, stack, frameBase, same.sp]

theorem add_public {s t x y : CPU} {hi : Bool} (p : Ready s hi x) (q : Ready t hi y)
    (same : SamePublic s t) : Crypto.BlsFpAdd.RISCV64.Standard.EntryPublic x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p.pc, q.pc, same.pc]
  · simp only [p.a, q.a, lane, Crypto.HMACSHA256.regionSlice, same.a]
  · simp only [p.b, q.b, lane, Crypto.HMACSHA256.regionSlice, same.b]
  · simp only [p.out, q.out, lane, Crypto.HMACSHA256.regionSlice, same.out]
  · rw [p.link, q.link, same.pc]
  · simp only [p.sp, q.sp, stack, frameBase, same.sp]

attribute [local irreducible] fullCode

theorem public_trace {base : Addr} (c d : Resources base) (same : SamePublic c.cpu d.cpu) :
    trace c.cpu = trace d.cpu := by
  let s := c.cpu
  let t := d.cpu
  have stack : (stack s).base = (stack t).base := congrArg (· - 32#64) same.sp
  have savePC : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(allocated s).1, (allocated t).1, same.pc]
  have saveSP : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 :=
    (allocated s).2.trans (stack.trans (allocated t).2.symm)
  have allocEq := sized_phase_public effect_checks.1 (by decide +kernel) same.pc (quiet _ _)
  have saveEq := sized_phase_public effect_checks.2.1 (by decide +kernel) savePC (sameStack saveSP)
  have beginEq : observations enter s = observations enter t := by
    simp only [enter_parts, observations_append]
    exact congrArg₂ List.append allocEq saveEq
  have branch0 := sized_phase_public effect_checks.2.2.2.1 (by decide +kernel)
    (show (entered s).pc = (entered t).pc by rw [entry_pc, entry_pc, same.pc]) (quiet _ _)
  have lowS : ScalarResult s false (lowDone s) := sub_result c (lower_ready s)
  have lowT : ScalarResult t false (lowDone t) := sub_result d (lower_ready t)
  have lowEq := entry_public (child_public (lower_ready s) (lower_ready t) same)
  have midEq := sized_phase_public effect_checks.2.2.1 (by decide +kernel)
    (show (lowDone s).pc = (lowDone t).pc by rw [lowS.pc, lowT.pc, same.pc]) (quiet _ _)
  have branch1 := sized_phase_public effect_checks.2.2.2.2.1 (by decide +kernel)
    (show (middle s).pc = (middle t).pc by rw [middle_pc lowS, middle_pc lowT, same.pc]) (quiet _ _)
  have highS : ScalarResult s true (highDone s) := add_result c (higher_ready lowS)
  have highT : ScalarResult t true (highDone t) := add_result d (higher_ready lowT)
  have highEq := Crypto.BlsFpAdd.RISCV64.Standard.entry_public (add_public (higher_ready lowS) (higher_ready lowT) same)
  have endPC : (highDone s).pc = (highDone t).pc := by rw [highS.pc, highT.pc, same.pc]
  have endSP : (highDone s).reg 2#5 = (highDone t).reg 2#5 := by rw [highS.sp, highT.sp, stack]
  have restoreEq := sized_phase_public effect_checks.2.2.2.2.2.1 (by decide +kernel) endPC
    (by change ∀ r ∈ ([2] : List Reg), _; exact sameStack endSP)
  have retPC : (runDecoded restore (highDone s)).pc = (runDecoded restore (highDone t)).pc := by
    rw [Crypto.AES128CTR.RISCV64.linear_run_pc restore _ (by decide +kernel),
      Crypto.AES128CTR.RISCV64.linear_run_pc restore _ (by decide +kernel), endPC]
  have retEq := sized_phase_public effect_checks.2.2.2.2.2.2 (by decide +kernel) retPC (quiet _ _)
  have endEq : observations leave (highDone s) = observations leave (highDone t) := by
    simp only [leave_parts, observations_append]
    exact congrArg₂ List.append restoreEq retEq
  change trace s = trace t
  simp only [trace, beginEq, branch0, lowEq, midEq, branch1, highEq, endEq]

end Crypto.BlsFp2MulNrStandard.RISCV64
