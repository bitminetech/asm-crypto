import Proofs.BlsFp2MulStandard.RISCVComplete
import Proofs.BlsFpMul.RISCVStandardTrace

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.Poly1305.RISCV64 (callerLeave)

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2 = b.reg 2
  result : a.reg 12 = b.reg 12
  left : a.reg 10 = b.reg 10
  right : a.reg 11 = b.reg 11
  link : a.reg 1 = b.reg 1

theorem SamePublic.layout {a b : CPU} (same : SamePublic a b) : layout a = layout b := by
  unfold Crypto.BlsFp2MulStandard.RISCV64.layout
  rw [same.stack, same.result, same.left, same.right]

private theorem none_public (a b : CPU) : ∀ r ∈ ([] : List Reg) ++ [], a.reg r = b.reg r := by simp

private theorem stack_public {a b : CPU} (eq : a.reg 2#5 = b.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), a.reg r = b.reg r := by
  intro r member
  have h : r = 2#5 := by simpa using member
  subst r
  exact eq

private theorem entry_public {a b : CPU} (same : SamePublic a b) :
    observations capture a = observations capture b := by
  have first := sized_phase_public entry_checks.2.2.1 (by decide +kernel) same.pc (none_public _ _)
  have pc : (runDecoded allocate a).pc = (runDecoded allocate b).pc := by
    rw [(allocated_registers a).1, (allocated_registers b).1, same.pc]
  have sp : (runDecoded allocate a).reg 2#5 = (runDecoded allocate b).reg 2#5 := by
    have aa : (runDecoded allocate a).reg 2#5 = (layout a).work := (allocated_registers a).2
    have bb : (runDecoded allocate b).reg 2#5 = (layout b).work := (allocated_registers b).2
    rw [aa, bb, same.layout]
  have second := sized_phase_public entry_checks.2.2.2 (by decide +kernel) pc (stack_public sp)
  rw [show capture = allocate ++ spill by decide +kernel, observations_append, observations_append, first, second]

private theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    exact congrArg (_ :: ·) (ih (op.step s))

private structure LeafPublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2 = b.reg 2
  result : a.reg 12 = b.reg 12
  left : a.reg 10 = b.reg 10
  right : a.reg 11 = b.reg 11
  link : a.reg 1 = b.reg 1

private theorem leaf_public (op : Operation) {a b : CPU} (same : LeafPublic a b) :
    observations (leafCode op) a = observations (leafCode op) b := by
  cases op
  · exact Crypto.BlsFpAdd.RISCV64.Standard.entry_public ⟨same.pc,same.left,same.right,same.result,same.link,same.stack⟩
  · exact Crypto.BlsFpSub.RISCV64.Standard.entry_public ⟨same.pc,same.left,same.right,same.result,same.link,same.stack⟩

  · change observations (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.map .core) a =
      observations (Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.map .core) b
    rw [observations_core, observations_core]
    apply Crypto.BlsFpMul.RISCV64.StandardCall.public_trace
    refine ⟨same.pc, ?_⟩
    intro r member
    simp only [Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [CPU.reg]
    · exact same.link
    · exact same.stack
    · exact same.left
    · exact same.right
    · exact same.result
private theorem site_public {a b curr next : CPU} (same : SamePublic a b) (site : Site)
    (pa : Pointers a curr) (pb : Pointers b next)
    (pcA : curr.pc = a.pc + BitVec.ofNat 64 (prepareOffset site))
    (pcB : next.pc = b.pc + BitVec.ofNat 64 (prepareOffset site))
    (ca : CallReady site a curr) (cb : CallReady site b next) :
    siteEvents site curr = siteEvents site next := by
  have argPc : curr.pc = next.pc := by rw [pcA, pcB, same.pc]
  have callPc : (actualArgs site curr).pc = (actualArgs site next).pc := by
    rw [args_pc site a curr pcA, args_pc site b next pcB, same.pc]
  have args := sized_phase_public
    (show sizedPhaseChecked 48 [] [] (arguments site) = true by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) argPc (none_public _ _)
  have call := sized_phase_public
    (show sizedPhaseChecked 48 [] [] [riscvOp site] = true by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) callPc (none_public _ _)
  have source (p : Slot) : resolved curr p = resolved next p := by
    rw [pa.resolve p, pb.resolve p, same.layout]
  have atLeaf : LeafPublic (actualEntry site curr) (actualEntry site next) := by
    refine ⟨?_, ca.stack.trans ((pa.scratch.trans (congrArg BlsFp2Mul.Layout.work same.layout)).trans pb.scratch.symm |>.trans cb.stack.symm),
      ca.destination.trans ((source _).trans cb.destination.symm), ca.left.trans ((source _).trans cb.left.symm),
      ca.right.trans ((source _).trans cb.right.symm), ?_⟩
    · rw [ca.callee, cb.callee]
      cases op : site.op <;> simp only [operationImage, Image.addr, same.pc]
    · rw [ca.link, cb.link, resumeAddr, resumeAddr, same.pc]
  have body := leaf_public site.op atLeaf
  simp only [siteEvents, siteHeadEvents, args, call, body]

private theorem leave_public {a b : CPU} (pc : a.pc = b.pc) (sp : a.reg 2#5 = b.reg 2#5) :
    observations finish a = observations finish b := by
  have first := sized_phase_public restore_checks.2.2.1 (by decide +kernel) pc (by
    intro r h
    exact stack_public sp r (by change r ∈ [2#5] ++ [] at h; simpa using h))
  have endPC : (runDecoded restore a).pc = (runDecoded restore b).pc := by
    rw [linear_run_pc restore a (by decide +kernel), linear_run_pc restore b (by decide +kernel), pc]
  have last := sized_phase_public restore_checks.2.2.2 (by decide +kernel) endPC (none_public _ _)
  rw [show finish = restore ++ leaveTail by decide +kernel, observations_append,
    observations_append, first, last]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem public_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    trace a.cpu = trace b.cpu := by
  obtain ⟨_, ⟨dataA⟩⟩ := run_body a
  obtain ⟨_, ⟨dataB⟩⟩ := run_body b
  have startA : (capturedState a.cpu).pc = a.cpu.pc + BitVec.ofNat 64 (prepareOffset .leftSum) := (captured a.cpu).pc
  have startB : (capturedState b.cpu).pc = b.cpu.pc + BitVec.ofNat 64 (prepareOffset .leftSum) := (captured b.cpu).pc
  have first : siteEvents .leftSum (capturedState a.cpu) = siteEvents .leftSum (capturedState b.cpu) :=
    site_public same .leftSum (capture_pointers _) (capture_pointers _) startA startB
    (call_ready _ _ _ startA) (call_ready _ _ _ startB)
  have phase (site : Site) {s t : CPU} (sp : Pointers a.cpu s) (tp : Pointers b.cpu t)
      (ca : s.pc = a.cpu.pc + BitVec.ofNat 64 (prepareOffset site))
      (cb : t.pc = b.cpu.pc + BitVec.ofNat 64 (prepareOffset site)) :
      siteEvents site s = siteEvents site t :=
    site_public same site sp tp ca cb (call_ready _ _ _ ca) (call_ready _ _ _ cb)
  have rightSum := phase .rightSum dataA.leftSum.pointers dataB.leftSum.pointers dataA.leftSum.pc dataB.leftSum.pc
  have cross := phase .cross dataA.rightSum.pointers dataB.rightSum.pointers dataA.rightSum.pc dataB.rightSum.pc
  have low := phase .low dataA.cross.pointers dataB.cross.pointers dataA.cross.pc dataB.cross.pc
  have high := phase .high dataA.low.pointers dataB.low.pointers dataA.low.pc dataB.low.pc
  have crossMinusLow := phase .crossMinusLow dataA.high.pointers dataB.high.pointers dataA.high.pc dataB.high.pc
  have imaginary := phase .imaginary dataA.crossMinusLow.pointers dataB.crossMinusLow.pointers dataA.crossMinusLow.pc dataB.crossMinusLow.pc
  have real := phase .real dataA.imaginary.pointers dataB.imaginary.pointers dataA.imaginary.pc dataB.imaginary.pc
  have pc : (afterBody a.cpu).pc = (afterBody b.cpu).pc := by
    rw [dataA.real.pc, dataB.real.pc, resumeAddr, resumeAddr, same.pc]
  have sp : (afterBody a.cpu).reg 2#5 = (afterBody b.cpu).reg 2#5 := by
    change (afterBody a.cpu).reg 2 = (afterBody b.cpu).reg 2
    rw [dataA.real.pointers.scratch, dataB.real.pointers.scratch, same.layout]
  simp only [trace, bodyEvents, entry_public same, first, rightSum, cross, low, high, crossMinusLow, imaginary, real, leave_public pc sp]

end Crypto.BlsFp2MulStandard.RISCV64
