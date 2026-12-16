import Proofs.KzgEvalToCoeff.ARMThird
import Proofs.KzgEvalToCoeff.Buffers
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.Kzg.EvalToCoeff.ARM64
open Crypto.Baseline (Region)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation projection_read64)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_permissions schedule_readable)

structure Handoff (base : Word) (s u : State) : Prop where
  pc : u.pc = fftBase base
  stack : u.sp = localStack s
  dest : u.readReg64 .x0 = s.readReg64 .x0
  count : u.readReg64 .x1 = inputAddress base arm64ReversalOrderDelta
  roots : u.readReg64 .x2 = s.readReg64 .x1
  flag : u.readReg64 .x3 = (inverseFlag base).base
  link : u.readReg64 .lr = base + 88#64
  live : u.status = .Running
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → u.mem.perm p = s.mem.perm p
  buffers : Buffers (poly s) (table s) s.mem u.mem

variable {base : Word} {s start mid actual after : State}
    {c : Invocation base s} {env : Environment base s}
    {before : List InstructionObservation} {rootEvents wrapperEvents reverseEvents : List InstructionObservation}
    {wrapper : ReversalWrapper (mid := mid) c env (before.length + rootEvents.length) wrapperEvents actual}
    {fpcr : BitVec 32}
    (first : FirstCall c env before start)
    (roots : RootsRun (start := start) c env before.length rootEvents mid)
    (reverse : ReversalRun wrapper fpcr reverseEvents after)

    {out : State} {obs : List InstructionObservation}
    (third : FftWrapper (mid := after) c env
      (before.length + rootEvents.length + wrapperEvents.length + reverseEvents.length) obs out)

private theorem project {u v : State} (same : Crypto.ARM64.Imported.CPUProjection u =
    Crypto.ARM64.Imported.CPUProjection v) :
    v.pc = u.pc ∧ v.sp = u.sp ∧ v.status = u.status ∧
      ∀ r, v.readReg64 r = u.readReg64 r := by
  refine ⟨(congrArg State.pc same).symm,(congrArg State.sp same).symm,
    (congrArg State.status same).symm,?_⟩
  intro r
  simpa only [projection_read64] using (congrArg (·.readReg64 r) same).symm

include first roots reverse third in
theorem FftWrapper.handoff : Handoff base s out := by
  obtain ⟨pc,sp,h19,h20⟩ := reverse.arguments roots
  obtain ⟨edge,stack,dest,n,a,f,link,live,_⟩ := fft_entry_registers pc
  obtain ⟨p0,s0,l0,reg⟩ := project third.cpu
  refine ⟨p0.trans edge,s0.trans (stack.trans sp),
    (reg _).trans (dest.trans h19),(reg _).trans n,(reg _).trans (a.trans h20),(reg _).trans f,
    (reg _).trans link,l0.trans (live.trans reverse.result.live),
    fun r listed p h => (third.cells p (.inl ⟨r,listed,h⟩)).symm.trans (reverse.fixed roots listed h),?_,?_,?_⟩
  · intro p held grant
    exact schedule_readable third.run p held (reverse.read p held
      (schedule_readable wrapper.run p held (schedule_readable roots.scheduled p held
        (schedule_readable first.scheduled p held grant))))
  · intro p held
    have middle := (schedule_permissions roots.scheduled p held).trans (schedule_permissions first.scheduled p held)
    refine (schedule_permissions third.run p held).trans (Eq.trans ?_ middle)
    by_cases hit : (poly s).Contains p
    · have poly : reverse.admission.call.array.Contains p := by rw [reverse.admission.array];exact hit
      have owns : reverse.admission.call.borrow.protected p := .inr poly
      have same := reverse.result.permissions p owns
      rw [reverse.admission.cpu] at same
      exact same.trans (schedule_permissions wrapper.run p held)
    · simp only [Arm64.Memory.perm, reverse.kept p held hit]
  · apply carry c.polyValid c.tableValid (data_ready roots reverse)
    intro p hit
    exact (third.cells p (.inr (.inr hit.symm))).symm

end Crypto.Kzg.EvalToCoeff.ARM64
