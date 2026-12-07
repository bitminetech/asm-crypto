import Proofs.BlsFp12Inverse.ARMInverse
import Proofs.BlsFp12Inverse.ARMRotate
import Proofs.BlsFp12Inverse.ARMNegate
import Proofs.BlsFp12Inverse.ARMSubtract

namespace Crypto.BlsFp12Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)

def childBound : Operation → Nat
  | .multiply .. => BlsFp6Mul.ARM64.stepsBound
  | .subtract .. => BlsFp6Sub.ARM64.code.length
  | .rotate _ => 164
  | .inverse _ => BlsFp6Inverse.ARM64.instructionBound
  | .negate _ => BlsFp6Neg.ARM64.code.length

def supported (site : Site) : Bool :=
  match site.operation with
  | .inverse _ => site == inverseSite
  | _ => true

theorem supported_plan : stages.all (fun stage => supported stage.1) = true := by decide +kernel

structure Ready (l : Layout) (m : Arm64.Memory) (op : Operation) : Prop where
  first : (coefficients l m op.first.group op.first.index).canonical
  second : ∀ b, op.second = some b → (coefficients l m b.group b.index).canonical

theorem Ready.of_initialized {l : Layout} {m : Arm64.Memory} {written : List (Fin 2)} {op : Operation}
    (canonical : CanonicalMemory l m written) (first : op.first.initialized written = true)
    (second : op.second.all (Operand.initialized written) = true) : Ready l m op :=
  ⟨canonical.ready op.first first, fun b present =>
    canonical.ready b (by simpa only [present, Option.all_some] using second)⟩

private theorem binary_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (x0 : s.readReg64 .x0 = t.readReg64 .x0) (x1 : s.readReg64 .x1 = t.readReg64 .x1)
    (x2 : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters (publicArgsFor 16 false) s t := by
  refine ⟨pc, sp, ?_⟩
  intro r eligible
  change r ∈ ([0, 1, 2, 30] : List (BitVec 5)) at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact x2
  · exact lr

private theorem unary_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (x0 : s.readReg64 .x0 = t.readReg64 .x0) (x1 : s.readReg64 .x1 = t.readReg64 .x1)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters (Crypto.BlsFpNeg.ARM64.publicArgs false) s t := by
  refine ⟨pc, sp, ?_⟩
  intro r eligible
  change r ∈ ([0, 1, 30] : List (BitVec 5)) at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact lr

private theorem rotate_count {base : Address} {s : State} {trace : BlsFp6MulV.ARM64.Trace}
    (route : BlsFp6MulV.ARM64.Route base s trace) : (trace.events s).length = 164 := by
  have child := route.child.route
  simp only [BlsFp6MulV.ARM64.Trace.events, BlsFp2MulNr.ARM64.Trace.events, List.length_append,
    List.length_singleton, route.entry.event_count, route.finish.event_count, child.start.event_count,
    child.subPath.event_count, child.args.event_count, child.addPath.event_count, child.finish.event_count]
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 18000 in
theorem child_pair {base : Address} (c d : Invocation base) {s t : State} {off : Nat}
    (site : Site) (left : Entered base c.cpu s site off) (right : Entered base d.cpu t site off)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (readyL : Ready (layout c.cpu) s.mem site.operation) (readyR : Ready (layout d.cpu) t.mem site.operation)
    (sameLayout : layout c.cpu = layout d.cpu) (sameSP : s.sp = t.sp) (legal : supported site = true) :
    ∃ a b events, events.length ≤ childBound site.operation ∧
      ChildResult base c.cpu s a site events ∧ ChildResult base d.cpu t b site events := by
  have pc := left.pc.trans right.pc.symm
  have link := left.link.trans right.link.symm
  have arg0 (a : Pointer) (h : site.arguments[0]? = some a) :
      s.readReg64 .x0 = t.readReg64 .x0 := by
    rw [left.argument0 a h, right.argument0 a h, sameLayout]
  have arg1 (a : Pointer) (h : site.arguments[1]? = some a) :
      s.readReg64 .x1 = t.readReg64 .x1 := by
    rw [left.argument1 a h, right.argument1 a h, sameLayout]
  have arg2 (a : Pointer) (h : site.arguments[2]? = some a) :
      s.readReg64 .x2 = t.readReg64 .x2 := by
    rw [left.argument2 a h, right.argument2 a h, sameLayout]
  rcases site with ⟨dst, op⟩
  cases op with
  | multiply a b =>
    exact multiply_pair c d dst a b left right ctxL ctxR readyL.first (readyL.second b rfl)
      readyR.first (readyR.second b rfl) sameLayout sameSP
  | subtract a b =>
    obtain ⟨es, rs, obsS⟩ := Sub.execute c dst a b left ctxL readyL.first (readyL.second b rfl)
    obtain ⟨et, rt, obsT⟩ := Sub.execute d dst a b right ctxR readyR.first (readyR.second b rfl)
    have sharedInputs := binary_public pc sameSP (arg0 (.target dst) rfl)
      (arg1 (.source a) rfl) (arg2 (.source b) rfl) link
    have shared := trace_of_public_for obsS obsT sharedInputs (by decide +kernel)
    exact ⟨_, _, es, obsS.event_count.le, rs, shared.symm ▸ rt⟩
  | negate a =>
    obtain ⟨es, rs, obsS⟩ := Neg.execute c dst a left ctxL readyL.first
    obtain ⟨et, rt, obsT⟩ := Neg.execute d dst a right ctxR readyR.first
    have sharedInputs := unary_public pc sameSP (arg0 (.target dst) rfl) (arg1 (.source a) rfl) link
    have shared := BlsFp6Neg.ARM64.public_trace obsS obsT sharedInputs
    exact ⟨_, _, es, obsS.event_count.le, rs, shared.symm ▸ rt⟩
  | rotate a =>
    obtain ⟨es, bs, obsS, rs⟩ := Rotate.execution c dst a left ctxL readyL.first
    obtain ⟨et, bt, obsT, rt⟩ := Rotate.execution d dst a right ctxR readyR.first
    have sharedInputs : BlsFp6MulV.ARM64.SamePublic s t :=
      ⟨pc, sameSP, arg1 (.source a) rfl, arg0 (.target dst) rfl, link⟩
    have shared := BlsFp6MulV.ARM64.public_trace bs bt sharedInputs obsS (pc.symm ▸ obsT)
    exact ⟨_, _, es.events s, (rotate_count obsS).le, rs, shared.symm ▸ rt⟩
  | inverse a =>
    have exactSite : (⟨dst, Operation.inverse a⟩ : Site) = inverseSite := beq_iff_eq.mp legal
    have dest : dst = .scratch 1 := congrArg Site.destination exactSite
    have op : a = .scratch 0 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst dst a
    exact inverse_pair c d left right ctxL ctxR readyL.first readyR.first sameLayout sameSP

end Crypto.BlsFp12Inverse.ARM64
