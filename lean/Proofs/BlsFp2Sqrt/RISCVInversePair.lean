import Proofs.BlsFp2Sqrt.RISCVInverseChild
import Proofs.BlsFp2Sqrt.RISCVInverseRead

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFpNeg (modulus)

private theorem slot_public {base : Addr} {c d : Invocation base} (same : SamePublic c d) (i : Fin 4) :
    slot c.cpu i = slot d.cpu i := by
  unfold slot frame
  rw [same.stack]

structure InverseResult {base : Addr} (c : Invocation base) (before out : CPU) : Prop where
  value : (readLimbs out.mem (slot c.cpu 0).base).value =
    fromFp ((toFp (readLimbs before.mem (slot c.cpu 1).base).value).inverse)
  returns : out.pc = resume 10 base
  stack : out.reg 2#5 = (workArea c.cpu).base
  pointers : Pointers c out
  keptMask : out.reg 8#5 = before.reg 8#5
  keptTag : out.reg 19#5 = before.reg 19#5
  context : Context c out
  permission : ∀ p, out.mem.perm p = before.mem.perm p
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → ¬(slot c.cpu 0).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem inverse_result {base : Addr} {c : Invocation base} {s t out : CPU} {trace : List (List Access)}
    (entry : InverseAt c s t) (ctx : Context c t)
    (reduced : (readLimbs t.mem (slot c.cpu 1).base).value < modulus)
    (path : BlsFpInverse.RISCV64.Standard.Native (inverseInvocation entry ctx reduced) trace out) :
    InverseResult c t out := by
  obtain ⟨src, dst, area⟩ := inverse_regions entry
  have facts := BlsFpInverse.RISCV64.Standard.native_serial path
  have initial := inverse_cpu entry ctx reduced
  have value := facts.value
  rw [initial, dst, BlsFpInverse.RISCV64.Standard.inverseValue, BlsFpInverse.RISCV64.Standard.inputValue, src] at value
  have returned := facts.pc
  rw [initial] at returned
  have stack := facts.stack
  rw [initial] at stack
  have perm := BlsFpInverse.RISCV64.Standard.native_permissions path
  rw [initial] at perm
  have frame := facts.frame
  rw [initial, area, dst] at frame
  have readable := inverse_keeps_read path
  rw [initial] at readable
  have resultCtx := ctx.advance_child perm readable (fun p shared =>
    frame p (fun h => c.separated p (.inl (child_inside c p h)) shared)
      (fun h => c.separated p (.inl (slot_inside c 0 h)) shared))
  have ps : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
    intro i
    exact (facts.saved i).trans (congrArg (fun cpu : CPU =>
      cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) initial)
  have work := stack.trans entry.pointers.work
  have pointers : Pointers c out :=
    ⟨work, (ps 3).trans entry.pointers.input, (ps 2).trans entry.pointers.output,
      (ps 6).trans entry.pointers.exponent⟩
  exact ⟨value, returned.trans entry.link, work, pointers, ps 1, ps 4, resultCtx, perm, frame⟩

set_option maxRecDepth 19000 in
theorem inverse_pair {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {s t a b : CPU} (first : InverseAt c s a) (second : InverseAt d t b)
    (left : Context c a) (right : Context d b)
    (reducedS : (readLimbs a.mem (slot c.cpu 1).base).value < modulus)
    (reducedT : (readLimbs b.mem (slot d.cpu 1).base).value < modulus) :
    ∃ x y trace, trace.length ≤ BlsFpInverse.RISCV64.Standard.instructionBound ∧
      Native c a trace x ∧ Native d b trace y ∧ InverseResult c a x ∧ InverseResult d b y := by
  let p := inverseInvocation first left reducedS
  let q := inverseInvocation second right reducedT
  have cpuP : p.cpu = a := inverse_cpu first left reducedS
  have cpuQ : q.cpu = b := inverse_cpu second right reducedT
  obtain ⟨srcA, dstA, _⟩ := inverse_regions first
  obtain ⟨srcB, dstB, _⟩ := inverse_regions second
  have pub : BlsFpInverse.RISCV64.Standard.SamePublic p q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cpuP, cpuQ, first.pointers.work, second.pointers.work, work_address, work_address, same.stack]
    · rw [cpuP, cpuQ, srcA, srcB, slot_public same 1]
    · rw [cpuP, cpuQ, dstA, dstB, slot_public same 0]
    · rw [cpuP, cpuQ]; exact first.link.trans second.link.symm
  obtain ⟨x, y, trace, bound, runA, runB⟩ := BlsFpInverse.RISCV64.Standard.paired pub
  have scopedP : UnderScope c p.cpu := cpuP.symm ▸ left.scopePermissions
  have scopedQ : UnderScope d q.cpu := cpuQ.symm ▸ right.scopePermissions
  have inclP : ∀ address, (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) p.cpu).protected address →
      (scope base c.cpu).protected address := by rw [cpuP]; exact inverse_held first
  have inclQ : ∀ address, (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) q.cpu).protected address →
      (scope base d.cpu).protected address := by rw [cpuQ]; exact inverse_held second
  have nativeA : Native c p.cpu trace x := .inverse p scopedP inclP runA
  have nativeB : Native d q.cpu trace y := .inverse q scopedQ inclQ runB
  rw [cpuP] at nativeA
  rw [cpuQ] at nativeB
  exact ⟨x, y, trace, bound, nativeA, nativeB, inverse_result first left reducedS runA,
    inverse_result second right reducedT runB⟩

end Crypto.BlsFp2Sqrt.RISCV64
