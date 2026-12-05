import Proofs.BlsFp2MulFp.RISCVComplete
import Proofs.BlsFp2Mul.RISCVTrace

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.Poly1305.RISCV64 (callerLeave)

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  result : a.reg 10#5 = b.reg 10#5
  input : a.reg 11#5 = b.reg 11#5
  scalar : a.reg 12#5 = b.reg 12#5
  link : a.reg 1 = b.reg 1

theorem SamePublic.layout {a b : CPU} (same : SamePublic a b) : layout a = layout b := by
  unfold Crypto.BlsFp2MulFp.RISCV64.layout Crypto.BlsFp2MulFp.RISCV64.stack
  have sp : a.reg 2 = b.reg 2 := same.stack
  have dst : a.reg 10 = b.reg 10 := same.result
  have src : a.reg 11 = b.reg 11 := same.input
  have scalar : a.reg 12 = b.reg 12 := same.scalar
  rw [sp, dst, src, scalar]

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
    change (runDecoded allocate a).reg 2 = (runDecoded allocate b).reg 2
    have eq : a.reg 2 = b.reg 2 := same.stack
    rw [(allocated_registers a).2, (allocated_registers b).2, eq]
  have second := sized_phase_public entry_checks.2.2.2 (by decide +kernel) pc (stack_public sp)
  rw [show capture = allocate ++ spill by decide +kernel, observations_append, observations_append, first, second]

private theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    exact congrArg (_ :: ·) (ih (op.step s))

private theorem leaf_public {a b : CPU} (same : Crypto.BlsFp2Mul.RISCV64.SamePublic a b) :
    observations montgomeryCode a = observations montgomeryCode b := by
  change observations (Crypto.BlsFpMul.RISCV64.code.map .core) a =
    observations (Crypto.BlsFpMul.RISCV64.code.map .core) b
  rw [observations_core, observations_core]
  apply Crypto.BlsFpMul.RISCV64.public_trace
  refine ⟨same.pc, ?_⟩
  intro r member
  simp only [Crypto.BlsFpMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact same.link
  · exact same.stack
  · exact same.result
  · exact same.left
  · exact same.right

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
  have atLeaf : Crypto.BlsFp2Mul.RISCV64.SamePublic (actualEntry site curr) (actualEntry site next) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ca.callee, cb.callee]
      simp only [Image.addr, same.pc]
    · change (actualEntry site curr).reg 2 = (actualEntry site next).reg 2
      have eq : a.reg 2 = b.reg 2 := same.stack
      rw [ca.stack, cb.stack, pa.stack, pb.stack, eq]
    · change (actualEntry site curr).reg 10 = (actualEntry site next).reg 10
      rw [ca.destination, cb.destination, pa.destination, pb.destination, same.layout]
    · change (actualEntry site curr).reg 11 = (actualEntry site next).reg 11
      rw [ca.left, cb.left, pa.left, pb.left, same.layout]
    · change (actualEntry site curr).reg 12 = (actualEntry site next).reg 12
      rw [ca.right, cb.right, pa.scalar, pb.scalar, same.layout]
    · rw [ca.link, cb.link, resumeAddr, resumeAddr, same.pc]
  have body := leaf_public atLeaf
  simp only [siteEvents, siteHeadEvents, args, call, body]

private theorem leave_public {a b : CPU} (pc : a.pc = b.pc) (sp : a.reg 2#5 = b.reg 2#5) :
    observations ((callerLeave 0).map .core) a = observations ((callerLeave 0).map .core) b := by
  have first := sized_phase_public restore_checks.2.2.1 (by decide +kernel) pc (by
    intro r h
    exact stack_public sp r (by change r ∈ [2#5] ++ [] at h; simpa using h))
  have endPC : (runDecoded restore a).pc = (runDecoded restore b).pc := by
    rw [linear_run_pc restore a (by decide +kernel), linear_run_pc restore b (by decide +kernel), pc]
  have last := sized_phase_public restore_checks.2.2.2 (by decide +kernel) endPC (none_public _ _)
  rw [show (callerLeave 0).map Op.core = restore ++ finish by decide +kernel, observations_append,
    observations_append, first, last]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem public_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    trace a.cpu = trace b.cpu := by
  obtain ⟨_, ⟨dataA⟩⟩ := run_body a
  obtain ⟨_, ⟨dataB⟩⟩ := run_body b
  have startA : (capturedState a.cpu).pc = a.cpu.pc + BitVec.ofNat 64 (prepareOffset .low) := (captured a.cpu).pc
  have startB : (capturedState b.cpu).pc = b.cpu.pc + BitVec.ofNat 64 (prepareOffset .low) := (captured b.cpu).pc
  have sum : siteEvents .low (capturedState a.cpu) = siteEvents .low (capturedState b.cpu) :=
    site_public same .low (capture_pointers _) (capture_pointers _) startA startB
    (call_ready _ _ _ startA) (call_ready _ _ _ startB)
  have phase (site : Site) {s t : CPU} (sp : Pointers a.cpu s) (tp : Pointers b.cpu t)
      (ca : s.pc = a.cpu.pc + BitVec.ofNat 64 (prepareOffset site))
      (cb : t.pc = b.cpu.pc + BitVec.ofNat 64 (prepareOffset site)) :
      siteEvents site s = siteEvents site t :=
    site_public same site sp tp ca cb (call_ready _ _ _ ca) (call_ready _ _ _ cb)
  have high := phase .high dataA.low.pointers dataB.low.pointers dataA.low.pc dataB.low.pc
  have pc : (afterBody a.cpu).pc = (afterBody b.cpu).pc := by
    rw [dataA.high.pc, dataB.high.pc, resumeAddr, resumeAddr, same.pc]
  have sp : (afterBody a.cpu).reg 2#5 = (afterBody b.cpu).reg 2#5 := by
    change (afterBody a.cpu).reg 2 = (afterBody b.cpu).reg 2
    have eq : a.cpu.reg 2 = b.cpu.reg 2 := same.stack
    rw [dataA.high.pointers.stack, dataB.high.pointers.stack, eq]
  simp only [trace, bodyEvents, entry_public same, sum, high, leave_public pc sp]

end Crypto.BlsFp2MulFp.RISCV64
