import Proofs.BlsFp12Inverse.RISCVChildPaths

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Neg (readFp6)

abbrev Kept := BlsFp6Inverse.RISCV64.Kept

structure ChildResult {base : Addr} (c : Invocation base) (s t : CPU) (site : Site)
    (trace : List (List Access)) : Prop where
  path : Native c s trace t
  context : Context c t
  step : Step (layout c.cpu) site s.mem t.mem
  returns : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  kept : Kept s t

private theorem fp2_permissions {base : Addr} {c : BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events}
    (path : BlsFp2Inverse.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | empty => rfl
  | segment _ _ replay => exact BlsFp2Inverse.RISCV64.segment_permissions replay p
  | inverse _ _ native => exact BlsFpInverse.RISCV64.Standard.native_permissions native p
  | append _ _ first last => exact last.trans first

private theorem fp6_permissions {base : Addr} {c : BlsFp6Inverse.RISCV64.Invocation base}
    {s t : CPU} {events}
    (path : BlsFp6Inverse.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | segment _ _ replay => exact BlsFp2Inverse.RISCV64.segment_permissions replay p
  | inverse _ _ _ _ child => exact fp2_permissions child p
  | append _ _ first last => exact last.trans first

private theorem replay_permission {bytes : List (Array UInt8)} {base : Addr}
    {s t : CPU} {events} (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    (access : Access) (grant : access.permitted s.mem = true) : access.permitted t.mem = true := by
  induction path with
  | nil => exact grant
  | step _ allowed _ ih =>
    exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ access grant)

private theorem quadratic_permission {base : Addr} {c : BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events} (path : BlsFp2Inverse.RISCV64.Native c s events t)
    (access : Access) (grant : access.permitted s.mem = true) : access.permitted t.mem = true := by
  induction path with
  | empty => exact grant
  | segment _ _ replay => exact replay_permission replay access grant
  | inverse _ _ native => exact BlsFpInverse.RISCV64.Standard.native_preserves_access native access grant
  | append _ _ first last => exact last (first grant)

private theorem sextic_permission {base : Addr} {c : BlsFp6Inverse.RISCV64.Invocation base}
    {s t : CPU} {events} (path : BlsFp6Inverse.RISCV64.Native c s events t)
    (access : Access) (grant : access.permitted s.mem = true) : access.permitted t.mem = true := by
  induction path with
  | nil => exact grant
  | segment _ _ replay => exact replay_permission replay access grant
  | inverse _ _ _ _ child => exact quadratic_permission child access grant
  | append _ _ first last => exact last (first grant)

theorem Context.of_kept {base : Addr} {c : Invocation base} {s t : CPU}
    (ctx : Context c s) (perms : ∀ p, t.mem.perm p = s.mem.perm p)
    (permission : ∀ a : Access, a.permitted s.mem = true → a.permitted t.mem = true)
    (untouched : ∀ p, ¬(scope c.cpu).exclusive p → t.mem.cells p = s.mem.cells p) :
    Context c t := by
  have code (i : Image) (j : Nat) (fits : j < byteLength i.bytes + 2) :
      t.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) = s.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) := by
    apply untouched
    intro exclusive
    exact c.separated _ exclusive (.inl ⟨i, caller_region_contains_offset (i.region c.cpu)
      (c.placement i).window.noWrap j fits⟩)
  refine ⟨⟨?_, ?_, ctx.mapped.aligned, ?_⟩, fun p => (perms p).trans (ctx.permissions p), ?_, ?_⟩
  · intro i j fits
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (code i j (by omega)))).trans (ctx.mapped.code i j fits)
  · intro i
    exact (canExec_cells_eq _ _ _ _ (code i)).trans (ctx.mapped.exec i)
  · intro rotate j fits
    let i := fetchImage rotate
    have bound : j < 2 := by cases rotate <;> exact fits
    have keep := code i (byteLength i.bytes + j) (by omega)
    exact (read8_of_cell _ keep).trans (ctx.mapped.suffix rotate j fits)
  · exact fun a granted => permission a (ctx.permission a granted)
  · intro p held
    exact (untouched p (fun w => c.separated p w (.inr (.inl held)))).trans (ctx.constant p held)

private theorem inverse_result {base : Addr} (c : Invocation base) {s t : CPU} {off : Nat} {trace}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c s) (even : off % 2 = 0)
    (canonical : (coefficients (layout c.cpu) s.mem .scratch 0).canonical)
    (path : BlsFp6Inverse.RISCV64.Native (inverse_invocation c entry ctx even canonical) s trace t)
    (result : BlsFp6Inverse.RISCV64.SerialResult (inverse_invocation c entry ctx even canonical) t) :
    ChildResult c s t inverseSite trace := by
  let l := layout c.cpu
  have frame (p : Addr) (outsideChild : ¬l.child.Contains p)
      (outsideResult : ¬(l.field .scratch 1).Contains p) : t.mem.cells p = s.mem.cells p := by
    apply result.frame p
    · change ¬(BlsFp6Inverse.RISCV64.frame s).Contains p
      simpa only [inverse_frame entry] using outsideChild
    · change ¬(⟨s.reg 11#5, 288⟩ : Region).Contains p
      rw [inverse_output entry]
      exact outsideResult
  have localStep : Step l inverseSite s.mem t.mem := by
    refine ⟨?_, frame⟩
    have numeric := result.value
    change (readFp6 t.mem (s.reg 11#5)).values =
      BlsFp6Inverse.reference (readFp6 s.mem (s.reg 10#5)).bytes at numeric
    rw [inverse_input entry, inverse_output entry] at numeric
    exact numeric
  have outsideBorrow (p : Addr) (away : ¬(scope c.cpu).exclusive p) : t.mem.cells p = s.mem.cells p :=
    frame p (fun h => away (.inr (child_inside c p h)))
      (fun h => away (output_exclusive c (.scratch 1) p h))
  exact ⟨.inverse entry ctx even canonical path, ctx.of_kept (fp6_permissions path) (sextic_permission path) outsideBorrow,
    localStep, result.returns, result.stack, result.regs⟩

private theorem pair_invocations {base base' : Addr} (fixed : base = base')
    (one : BlsFp6Inverse.RISCV64.Invocation base) (two : BlsFp6Inverse.RISCV64.Invocation base')
    (same : BlsFp6Inverse.RISCV64.Public one.cpu two.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp6Inverse.RISCV64.instructionBound ∧
      BlsFp6Inverse.RISCV64.Native one one.cpu trace outL ∧
      BlsFp6Inverse.RISCV64.Native two two.cpu trace outR ∧
      BlsFp6Inverse.RISCV64.SerialResult one outL ∧ BlsFp6Inverse.RISCV64.SerialResult two outR := by
  cases fixed
  exact BlsFp6Inverse.RISCV64.paired one two same

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem inverse_pair {base : Addr} (c d : Invocation base) {s t : CPU} {off : Nat}
    (left : Entered c.cpu s inverseSite off) (right : Entered d.cpu t inverseSite off)
    (ctxL : Context c s) (ctxR : Context d t) (even : off % 2 = 0)
    (canonL : (coefficients (layout c.cpu) s.mem .scratch 0).canonical)
    (canonR : (coefficients (layout d.cpu) t.mem .scratch 0).canonical)
    (samePC : c.cpu.pc = d.cpu.pc) (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ BlsFp6Inverse.RISCV64.instructionBound ∧
      ChildResult c s outL inverseSite events ∧ ChildResult d t outR inverseSite events := by
  have fixed : inverseBase c.cpu = inverseBase d.cpu :=
    congrArg (fun p => p + BitVec.ofInt 64 riscvInverseDelta) samePC
  let one := inverse_invocation c left ctxL even canonL
  let two := inverse_invocation d right ctxR even canonR
  have same : BlsFp6Inverse.RISCV64.Public s t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change s.reg 10#5 = t.reg 10#5
      rw [inverse_input left, inverse_input right, sameLayout]
    · change s.reg 11#5 = t.reg 11#5
      rw [inverse_output left, inverse_output right, sameLayout]
    · change s.reg 2#5 = t.reg 2#5
      rw [left.pointers.work, right.pointers.work]
      exact congrArg (fun l : Layout => l.base .scratch) sameLayout
    · change s.reg 1#5 = t.reg 1#5
      rw [left.link, right.link, samePC]
  obtain ⟨outL, outR, events, bound, walkL, walkR, rL, rR⟩ := pair_invocations fixed one two same
  exact ⟨outL, outR, events, bound, inverse_result c left ctxL even canonL walkL rL,
    inverse_result d right ctxR even canonR walkR rR⟩

end Crypto.BlsFp12Inverse.RISCV64
