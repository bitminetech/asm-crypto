import Proofs.BlsFp6SubStandard.RISCVSerial

namespace Crypto.BlsFp6SubStandard.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.BlsFp2SubStandard.RISCV64 (allocate save restore ret entered enter leave enter_parts leave_parts
  allocated entry_pc)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked)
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

private theorem child_public {a b s t : CPU} {i : Fin 3} (l : Ready a i s) (r : Ready b i t)
    (same : SamePublic a b) :
    Crypto.BlsFp2SubStandard.RISCV64.SamePublic s t := by
  refine ⟨by rw [l.pc, r.pc, same.pc], by rw [l.sp,r.sp,upper_base,upper_base,same.sp],
    by rw [l.link,r.link,resume,resume,same.pc], ?_, ?_, ?_⟩
  · simp only [l.a,r.a,lane,Crypto.HMACSHA256.regionSlice,same.a]
  · simp only [l.b,r.b,lane,Crypto.HMACSHA256.regionSlice,same.b]
  · simp only [l.out,r.out,lane,Crypto.HMACSHA256.regionSlice,same.out]

private theorem branch_public {s t : CPU} (i : Fin 3) (pc : s.pc = t.pc) :
    observations [branch (callOffset i)] s = observations [branch (callOffset i)] t := by
  have checks : sizedPhaseChecked 32 [] [] [branch (callOffset i)] = true := by
    fin_cases i <;> decide +kernel
  exact sized_phase_public checks (by fin_cases i <;> decide +kernel) pc (quiet _ _)

private theorem setup_public {s t : CPU} (i : Fin 3) (pc : s.pc = t.pc) :
    observations (args (BitVec.ofNat 64 (offset i))) s =
      observations (args (BitVec.ofNat 64 (offset i))) t := by
  have checks : sizedPhaseChecked 32 [] [] (args (BitVec.ofNat 64 (offset i))) = true := by
    fin_cases i <;> decide +kernel
  exact sized_phase_public checks (by fin_cases i <;> decide +kernel) pc (quiet _ _)

private theorem child_trace_for {a b : Addr}
    (l : Crypto.BlsFp2SubStandard.RISCV64.Resources a)
    (r : Crypto.BlsFp2SubStandard.RISCV64.Resources b)
    (same : Crypto.BlsFp2SubStandard.RISCV64.SamePublic l.cpu r.cpu) :
    childTrace l.cpu = childTrace r.cpu := by
  have eq : a = b := l.pc.symm.trans (same.pc.trans r.pc)
  subst b
  exact Crypto.BlsFp2SubStandard.RISCV64.public_trace l r same

attribute [local irreducible] Crypto.BlsFp2SubStandard.RISCV64.native lowEntry midEntry highEntry

theorem paired {base : Addr} (c d : Resources base) (l : Run c.cpu) (r : Run d.cpu)
    (same : SamePublic c.cpu d.cpu) : trace c.cpu = trace d.cpu := by
  let s := c.cpu
  let t := d.cpu
  have stack : (upper s).base = (upper t).base := by rw [upper_base,upper_base,same.sp]
  have savePC : (runDecoded allocate s).pc = (runDecoded allocate t).pc := by
    rw [(allocated s).1, (allocated t).1, same.pc]
  have saveSP : (runDecoded allocate s).reg 2#5 = (runDecoded allocate t).reg 2#5 := by
    rw [(allocated s).2, (allocated t).2]
    exact congrArg (· - 32#64) same.sp
  have allocEq := sized_phase_public (show sizedPhaseChecked 32 [] [] allocate = true by decide +kernel)
    (by decide +kernel) same.pc (quiet _ _)
  have saveEq := sized_phase_public (show sizedPhaseChecked 32 [] [2] save = true by decide +kernel)
    (by decide +kernel) savePC (sameStack saveSP)
  have beginEq : observations enter s = observations enter t := by
    simp only [enter_parts, observations_append]
    exact congrArg₂ List.append allocEq saveEq
  have branch0 := branch_public 0 (show (entered s).pc = (entered t).pc by rw [entry_pc,entry_pc,same.pc])
  obtain ⟨_, l0⟩ := l.lowPath
  obtain ⟨_, r0⟩ := r.lowPath
  have low := child_trace_for
    (child_resources c l0 l.low l.in0) (child_resources d r0 r.low r.in0) (child_public l.low r.low same)
  have pc0 : (native (lowEntry s)).pc = (native (lowEntry t)).pc := by
    rw [l.res0.pc, r.res0.pc, l.low.link, r.low.link, same.pc]
  have bridge0 := setup_public 1 pc0
  have branch1 := branch_public 1 (show (midReady s).pc = (midReady t).pc by
    unfold midReady
    rw [(expansion_facts 1 _).2.1,(expansion_facts 1 _).2.1,pc0])
  obtain ⟨_, l1⟩ := l.midPath
  obtain ⟨_, r1⟩ := r.midPath
  have mid := child_trace_for
    (child_resources c l1 l.mid l.in1) (child_resources d r1 r.mid r.in1) (child_public l.mid r.mid same)
  have pc1 : (native (midEntry s)).pc = (native (midEntry t)).pc := by
    rw [l.res1.pc, r.res1.pc, l.mid.link, r.mid.link, same.pc]
  have bridge1 := setup_public 2 pc1
  have branch2 := branch_public 2 (show (highReady s).pc = (highReady t).pc by
    unfold highReady
    rw [(expansion_facts 2 _).2.1,(expansion_facts 2 _).2.1,pc1])
  obtain ⟨_, l2⟩ := l.highPath
  obtain ⟨_, r2⟩ := r.highPath
  have high := child_trace_for
    (child_resources c l2 l.high l.in2) (child_resources d r2 r.high r.in2) (child_public l.high r.high same)
  have endPC : (native (highEntry s)).pc = (native (highEntry t)).pc := by
    rw [l.res2.pc, r.res2.pc, l.high.link, r.high.link, same.pc]
  have endSP : (native (highEntry s)).reg 2#5 = (native (highEntry t)).reg 2#5 := by
    exact (l.res2.registers 2 (by decide)).trans (l.high.sp.trans (stack.trans (r.high.sp.symm.trans (r.res2.registers 2 (by decide)).symm)))
  have restoreEq := sized_phase_public (show sizedPhaseChecked 32 [2] [] restore = true by decide +kernel)
    (by decide +kernel) endPC
    (by change ∀ r ∈ ([2] : List Reg), _; exact sameStack endSP)
  have retPC : (runDecoded restore (native (highEntry s))).pc = (runDecoded restore (native (highEntry t))).pc := by
    rw [Crypto.AES128CTR.RISCV64.linear_run_pc restore _ (by decide +kernel),
      Crypto.AES128CTR.RISCV64.linear_run_pc restore _ (by decide +kernel), endPC]
  have retEq := sized_phase_public (show sizedPhaseChecked 32 [] [] ret = true by decide +kernel)
    (by decide +kernel) retPC (quiet _ _)
  have endEq : observations leave (native (highEntry s)) = observations leave (native (highEntry t)) := by
    simp only [leave_parts, observations_append]
    exact congrArg₂ List.append restoreEq retEq
  change observations [branch 16] (entered s) = observations [branch 16] (entered t) at branch0
  change observations [branch 32] (midReady s) = observations [branch 32] (midReady t) at branch1
  change observations [branch 48] (highReady s) = observations [branch 48] (highReady t) at branch2
  change observations (args 96) (native (lowEntry s)) = observations (args 96) (native (lowEntry t)) at bridge0
  change observations (args 192) (native (midEntry s)) = observations (args 192) (native (midEntry t)) at bridge1
  change childTrace (lowEntry s) = childTrace (lowEntry t) at low
  change childTrace (midEntry s) = childTrace (midEntry t) at mid
  change childTrace (highEntry s) = childTrace (highEntry t) at high
  change trace s = trace t
  unfold trace
  rw [beginEq, branch0, low, bridge0, branch1, mid, bridge1, branch2, high, endEq]

end Crypto.BlsFp6SubStandard.RISCV64
