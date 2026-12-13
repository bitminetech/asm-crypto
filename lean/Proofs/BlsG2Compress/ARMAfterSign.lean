import Proofs.BlsG2Compress.ARMSignCall

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_pc view_sp view_live)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

local notation "Sign" => Crypto.BlsFp2SignBit.ARM64.StandardCall.Invocation

structure AfterSign (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 176
  platform : Platform before out
  infinity : out.readReg64 .x21 = before.readReg64 .x21
  sign : out.mem.read64 (signArea origin).base = signOf origin
  unchanged : ∀ p, ¬(signWork origin).Contains p → ¬(signArea origin).Contains p →
    out.mem.cells p = before.mem.cells p

theorem sign_cpu {base : Address} (c : Invocation base) {s : State}
    (entry : Cursor base c.cpu s 164) (context : Context base c.cpu (entered .signBit s)) (canonical) :
    (signInvocation c entry context canonical).cpu = signView base s := rfl

set_option maxRecDepth 23000 in
set_option maxHeartbeats 8500000 in
private theorem sign_restore {base : Address} (c : Invocation base) {s t : State} {events}
    (before : ThroughBytes base c.cpu s)
    (ctx : Context base c.cpu (entered .signBit s))
    (walk : LinkedExecution (Crypto.BlsFp2SignBit.ARM64.StandardCall.imageAt (signAddress base))
      (signInvocation c before.cursor ctx before.yCanonical).cpu events t)
    (verdict : Crypto.BlsFp2SignBit.ARM64.StandardCall.Result (signInvocation c before.cursor ctx before.yCanonical) t) :
    ∃ out, LinkedExecution (imageAt base) (entered .signBit s) events out ∧ AfterSign base c.cpu s out := by
  let entry := entered .signBit s
  let narrowed := signScope (signAddress base) entry
  let inv := signInvocation c before.cursor ctx before.yCanonical
  have edge := entered_effect .signBit base s before.cursor.pc
  have geo := sign_geometry before.cursor
  have same := sign_cpu c before.cursor ctx before.yCanonical
  obtain ⟨out, run, projection, outside⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path walk entry same
  have stable (reg : Arm64.Reg) (i : Fin 13) (number : reg = .gpr (BitVec.ofNat 5 (18 + Fin.val i))) :
      out.readReg64 reg = entry.readReg64 reg := by
    have h := congrFun verdict.abi.nonvolatile i
    rw [projection, same] at h
    change (view narrowed out).readReg64 (.gpr (BitVec.ofNat 5 (18 + Fin.val i))) =
      (view narrowed entry).readReg64 (.gpr (BitVec.ofNat 5 (18 + Fin.val i))) at h
    rw [view_reg, view_reg] at h
    rw [number]
    exact h
  have dst : (signDestination inv.cpu).base = (signArea c.cpu).base := congrArg Region.base geo.output
  have src : (signSource inv.cpu).base = (affineY c.cpu).base := congrArg Region.base geo.input
  have low : (Crypto.BlsFp2SignBit.ARM64.StandardCall.coefficient inv.cpu false).base = (affineY c.cpu).base := by
    change (signSource inv.cpu).base + 0#64 = _
    rw [BitVec.add_zero, src]
  have high : (Crypto.BlsFp2SignBit.ARM64.StandardCall.coefficient inv.cpu true).base = (affineY c.cpu).base + 48#64 := by
    change (signSource inv.cpu).base + 48#64 = _
    rw [src]
  have signed := verdict.value
  change t.mem.read64 (signDestination inv.cpu).base =
    Crypto.BlsFp2SignBit.reference
      (readWords inv.cpu.mem (Crypto.BlsFp2SignBit.ARM64.StandardCall.coefficient inv.cpu false).base).bytes
      (readWords inv.cpu.mem (Crypto.BlsFp2SignBit.ARM64.StandardCall.coefficient inv.cpu true).base).bytes at signed
  rw [dst, low, high, projection, view_mem, restricted_read64, same, signView, view_mem,
    field_words_view, field_words_view, edge.memory] at signed
  have kept : Platform entry out := by
    have abi := platform_of_abi verdict.abi
    rw [projection, same] at abi
    exact platform_of_view narrowed abi
  refine ⟨out, embed_sign_bit run, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, (invoke_platform .signBit s).trans kept,
    (stable .x21 3 rfl).trans edge.infinity, signed.trans before.sign, ?_⟩⟩
  · have ret := verdict.returns
    rw [projection, view_pc, same, signView, view_reg, edge.link] at ret
    exact ret
  · have sp := verdict.abi.stack
    rw [projection, view_sp, same, signView, view_sp, edge.stack, before.cursor.stack] at sp
    exact sp
  · have live := verdict.running
    rw [projection, view_live] at live
    exact live
  · exact (stable .x19 1 rfl).trans (edge.input.trans before.cursor.input)
  · exact (stable .x20 2 rfl).trans (edge.output.trans before.cursor.output)
  · intro p work sign
    have away : ¬narrowed.exclusive p := by
      rintro (use | use)
      · exact work (geo.stack ▸ use)
      · exact sign (geo.output ▸ use)
    exact (outside p away).trans (congrArg (fun m : Arm64.Memory => m.cells p) edge.memory)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 9500000 in
theorem sign_pair {base : Address} (a b : Invocation base) {s t : State}
    (one : ThroughBytes base a.cpu s) (two : ThroughBytes base b.cpu t) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ Crypto.BlsFp2SignBit.ARM64.StandardCall.stepBound ∧
      LinkedExecution (imageAt base) s (invokeEvents .signBit s ++ events) outA ∧
      LinkedExecution (imageAt base) t (invokeEvents .signBit t ++ events) outB ∧
      AfterSign base a.cpu s outA ∧ AfterSign base b.cpu t outB := by
  let ctxA := one.context.enter .signBit one.cursor.pc
  let ctxB := two.context.enter .signBit two.cursor.pc
  let left := signInvocation a one.cursor ctxA one.yCanonical
  let right := signInvocation b two.cursor ctxB two.yCanonical
  have aEdge := entered_effect .signBit base s one.cursor.pc
  have bEdge := entered_effect .signBit base t two.cursor.pc
  have stack : s.sp = t.sp := by rw [one.cursor.stack, two.cursor.stack, same.stack]
  have publicInputs : Crypto.BlsFp2SignBit.ARM64.StandardCall.SamePublic left right := by
    unfold Crypto.BlsFp2SignBit.ARM64.StandardCall.SamePublic
    rw [show left.cpu = signView base s from sign_cpu _ _ _ _,
      show right.cpu = signView base t from sign_cpu _ _ _ _, signView, signView]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [view_sp, view_sp, aEdge.stack, bEdge.stack, stack]
    · simp only [view_reg]
      rw [aEdge.first, bEdge.first]
      exact congrArg (· + 96#64) stack
    · simp only [view_reg]
      rw [aEdge.second, bEdge.second]
      exact congrArg (· + 192#64) stack
    · rw [view_reg, view_reg, aEdge.link, bEdge.link]
  obtain ⟨a₁, b₁, d₁, e₁, f₁, h₁, _, _, pathA⟩ := Crypto.BlsFp2SignBit.ARM64.StandardCall.full_path left
  obtain ⟨a₂, b₂, d₂, e₂, f₂, h₂, _, _, pathB⟩ := Crypto.BlsFp2SignBit.ARM64.StandardCall.full_path right
  have equal := Crypto.BlsFp2SignBit.ARM64.StandardCall.traces_equal publicInputs pathA pathB
  have nativeB := pathB.linked
  rw [← equal] at nativeB
  obtain ⟨outA, runA, resultA⟩ := sign_restore a one ctxA pathA.linked (pathA.route.result pathA.grants pathA.original (Crypto.BlsFp2SignBit.ARM64.StandardCall.return_status pathA.route.linked pathA.grants pathA.route.stack) pathA.linked)
  obtain ⟨outB, runB, resultB⟩ := sign_restore b two ctxB nativeB (pathB.route.result pathB.grants pathB.original (Crypto.BlsFp2SignBit.ARM64.StandardCall.return_status pathB.route.linked pathB.grants pathB.route.stack) pathB.linked)
  exact ⟨outA, outB, _, pathA.bounded,
    (invoke_segment .signBit one.cursor.pc (one.context.loaded .wrapper) one.cursor.live).append runA,
    (invoke_segment .signBit two.cursor.pc (two.context.loaded .wrapper) two.cursor.live).append runB, resultA, resultB⟩

end Crypto.BlsG2Compress.ARM64
