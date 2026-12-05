import Proofs.BlsFp2Mul.RISCVComplete
import Proofs.BlsFpMul.RISCVTrace

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop)
open Crypto.Poly1305.RISCV64 (PublicFlow callerLeave)

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  result : a.reg 10#5 = b.reg 10#5
  left : a.reg 11#5 = b.reg 11#5
  right : a.reg 12#5 = b.reg 12#5
  link : a.reg 1 = b.reg 1

theorem SamePublic.layout {a b : CPU} (same : SamePublic a b) : layout a = layout b := by
  change (⟨a.reg 10#5, a.reg 11#5, a.reg 12#5, a.reg 2#5 - 304#64⟩ : Layout) =
    ⟨b.reg 10#5, b.reg 11#5, b.reg 12#5, b.reg 2#5 - 304#64⟩
  rw [same.stack, same.result, same.left, same.right]

private theorem none_public (a b : CPU) : ∀ r ∈ ([] : List Reg) ++ [], a.reg r = b.reg r := by simp

private theorem stack_public {a b : CPU} (eq : a.reg 2#5 = b.reg 2#5) :
    ∀ r ∈ ([2] : List Reg), a.reg r = b.reg r := by
  intro r member
  have h : r = 2#5 := by simpa using member
  subst r
  exact eq

private theorem entry_public {a b : CPU} (same : SamePublic a b) :
    observations savePointers a = observations savePointers b := by
  have first := sized_phase_public entry_checks.2.2.1 (by decide +kernel) same.pc (none_public _ _)
  have pc : (runDecoded allocate a).pc = (runDecoded allocate b).pc := by
    rw [(allocated_registers a).1, (allocated_registers b).1, same.pc]
  have sp : (runDecoded allocate a).reg 2#5 = (runDecoded allocate b).reg 2#5 := by
    have aa : (runDecoded allocate a).reg 2#5 = (layout a).work := (allocated_registers a).2
    have bb : (runDecoded allocate b).reg 2#5 = (layout b).work := (allocated_registers b).2
    rw [aa, bb, same.layout]
  have second := sized_phase_public entry_checks.2.2.2 (by decide +kernel) pc (stack_public sp)
  rw [show savePointers = allocate ++ spill by decide +kernel, observations_append, observations_append, first, second]

private theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    exact congrArg (_ :: ·) (ih (op.step s))

private theorem leaf_public (op : Operation) {a b : CPU} (same : SamePublic a b) :
    observations (leafCode op) a = observations (leafCode op) b := by
  cases op
  · change observations (Crypto.BlsFpMul.RISCV64.code.map .core) a =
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
  · exact Crypto.BlsFpAdd.RISCV64.public_trace ⟨same.pc,same.left,same.right,same.result,same.link,same.stack⟩
  · exact Crypto.BlsFpSub.RISCV64.public_trace ⟨same.pc,same.left,same.right,same.result,same.link,same.stack⟩

private theorem site_public {a b curr next : CPU} (same : SamePublic a b) (site : CallSite)
    (pa : Pointers a curr) (pb : Pointers b next)
    (pcA : curr.pc = a.pc + BitVec.ofNat 64 (prepareOffset site))
    (pcB : next.pc = b.pc + BitVec.ofNat 64 (prepareOffset site))
    (ca : CallReady site a curr) (cb : CallReady site b next) :
    siteEvents site curr = siteEvents site next := by
  have argPc : curr.pc = next.pc := by rw [pcA, pcB, same.pc]
  have callPc : (actualArgs site curr).pc = (actualArgs site next).pc := by
    rw [args_pc site a curr pcA, args_pc site b next pcB, same.pc]
  have args := sized_phase_public
    (show sizedPhaseChecked 48 [] [] (operationArgs site) = true by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) argPc (none_public _ _)
  have call := sized_phase_public
    (show sizedPhaseChecked 48 [] [] [riscvOp site] = true by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) callPc (none_public _ _)
  have source (p : Address) : resolved curr p = resolved next p := by
    rw [pa.resolve p, pb.resolve p, same.layout]
  have atLeaf : SamePublic (actualEntry site curr) (actualEntry site next) := by
    refine ⟨?_, ca.stack.trans ((pa.work.trans (congrArg Layout.work same.layout)).trans pb.work.symm |>.trans cb.stack.symm),
      ca.destination.trans ((source _).trans cb.destination.symm), ca.left.trans ((source _).trans cb.left.symm),
      ca.right.trans ((source _).trans cb.right.symm), ?_⟩
    · rw [ca.callee, cb.callee]
      cases op : site.operation <;> simp only [operationImage, Image.addr, riscvCallee, same.pc]
    · rw [ca.link, cb.link, resumeAddr, resumeAddr, same.pc]
  have body := leaf_public site.operation atLeaf
  simp only [siteEvents, siteHeadEvents, args, call, body]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7500000 in
private theorem body_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (n : Nat) (fits : n ≤ 8) : bodyEvents a.cpu n = bodyEvents b.cpu n := by
  induction n with
  | zero => exact entry_public same
  | succ n ih =>
    have h : n < 8 := by omega
    let i : Fin 8 := ⟨n,h⟩
    let site := siteAt i
    obtain ⟨pathA, fa⟩ := body_run a n (by omega)
    obtain ⟨pathB, fb⟩ := body_run b n (by omega)
    have pcA : (bodyState a.cpu n).pc = a.cpu.pc + BitVec.ofNat 64 (prepareOffset site) := by
      rw [fa.pc, (body_pc a.cpu i).1]
    have pcB : (bodyState b.cpu n).pc = b.cpu.pc + BitVec.ofNat 64 (prepareOffset site) := by
      rw [fb.pc, (body_pc b.cpu i).1]
    have ca := (enter_site site (pathA.keeps_placed a.placed) pcA).2
    have cb := (enter_site site (pathB.keeps_placed b.placed) pcB).2
    simp only [bodyEvents, dif_pos h]
    exact congrArg₂ List.append (ih (by omega)) (site_public same site fa.pointers fb.pointers pcA pcB ca cb)

private theorem copy_instruction_public {a b : CPU} (pc : a.pc = b.pc)
    (src : source a = source b) (dst : target a = target b) :
    observations copyLoop a = observations copyLoop b := by
  have first := sized_phase_public copy_parts.2.2.2.1 (by decide +kernel) pc (by
    intro r member
    change r ∈ ([29,30] : List Reg) at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact src
    · exact dst)
  have atControl : (runDecoded copyData a).pc = (runDecoded copyData b).pc := by
    rw [linear_run_pc copyData a (by decide +kernel), linear_run_pc copyData b (by decide +kernel), pc]
  have last := sized_phase_public copy_parts.2.2.2.2.1 (by decide +kernel) atControl (none_public _ _)
  rw [copy_parts.1, observations_append, observations_append, first, last]

private theorem copies_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : CPU} (pa : CopyReady a.cpu s) (pb : CopyReady b.cpu t) (n : Nat) (fits : n ≤ 6) :
    loopTrace s n = loopTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨av, au, aq⟩ := right_copy_addresses a pa
    obtain ⟨bv, bu, bq⟩ := right_copy_addresses b pb
    have u := copy_six s pa.live av au (Or.inr aq) n (by omega)
    have v := copy_six t pb.live bv bu (Or.inr bq) n (by omega)
    have pc : (runCopy s n).pc = (runCopy t n).pc := by rw [u.pc, v.pc, pa.atLoop, pb.atLoop, same.pc]
    have src : source (runCopy s n) = source (runCopy t n) := by rw [u.src, v.src, pa.src, pb.src, same.layout]
    have dst : target (runCopy s n) = target (runCopy t n) := by rw [u.dst, v.dst, pa.dst, pb.dst, same.layout]
    exact congrArg₂ List.append (ih (by omega)) (copy_instruction_public pc src dst)

private theorem to_copy {s curr : CPU} (p : Pointers s curr) (pc : curr.pc = s.pc + 122#64) :
    CopyReady s (prepareCopy curr) := by
  obtain ⟨src, dst, count, _, point, _⟩ := copy_setup curr
  refine ⟨src.trans (congrArg (· + 96#64) p.work), dst.trans (congrArg (· + 48#64) p.output), count, ?_⟩
  change (runDecoded setupCopy curr).pc = _
  rw [point, pc, BitVec.add_assoc]
  rfl

private theorem leave_public {a b : CPU} (pc : a.pc = b.pc) (sp : a.reg 2#5 = b.reg 2#5) :
    observations ((callerLeave 192).map .core) a = observations ((callerLeave 192).map .core) b := by
  have first := sized_phase_public restore_checks.2.2.1 (by decide +kernel) pc (by
    intro r h
    exact stack_public sp r (by change r ∈ [2#5] ++ [] at h; simpa using h))
  have endPC : (runDecoded restore a).pc = (runDecoded restore b).pc := by
    rw [linear_run_pc restore a (by decide +kernel), linear_run_pc restore b (by decide +kernel), pc]
  have last := sized_phase_public restore_checks.2.2.2 (by decide +kernel) endPC (none_public _ _)
  rw [show (callerLeave 192).map Op.core = restore ++ finish by decide +kernel, observations_append,
    observations_append, first, last]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem public_trace {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    trace a.cpu = trace b.cpu := by
  obtain ⟨pa, xa⟩ := body_run a 8 (by decide)
  obtain ⟨pb, xb⟩ := body_run b 8 (by decide)
  have pc : (bodyState a.cpu 8).pc = (bodyState b.cpu 8).pc := by rw [xa.pc, xb.pc, same.pc]
  have initCopy := sized_phase_public copy_parts.2.2.2.2.2 (by decide +kernel) pc (none_public _ _)
  have transfer := copies_public a b same (to_copy xa.pointers xa.pc) (to_copy xb.pointers xb.pc) 6 (by decide)
  have ma := (copy_result a _ xa.pointers xa.pc (pa.keeps_placed a.placed) (pa.keeps_permissions a.grants)).2
  have mb := (copy_result b _ xb.pointers xb.pc (pb.keeps_placed b.placed) (pb.keeps_permissions b.grants)).2
  have endPC : (copiedState a.cpu).pc = (copiedState b.cpu).pc := by
    change (afterCopy (bodyState a.cpu 8)).pc = (afterCopy (bodyState b.cpu 8)).pc
    rw [ma.pc, mb.pc, same.pc]
  have endSP : (copiedState a.cpu).reg 2#5 = (copiedState b.cpu).reg 2#5 := by
    change (afterCopy (bodyState a.cpu 8)).reg 2 = (afterCopy (bodyState b.cpu 8)).reg 2
    rw [ma.sp, mb.sp, same.layout]
  have endTrace := leave_public endPC endSP
  simp only [trace, body_public a b same 8 (by decide), copyTrace, initCopy, transfer, endTrace]

end Crypto.BlsFp2Mul.RISCV64
