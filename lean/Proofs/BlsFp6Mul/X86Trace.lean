import Proofs.BlsFp6Mul.X86Serial
import Proofs.BlsFp2Mul.X86Trace

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  dst : s.regs.get .rdi = t.regs.get .rdi
  left : s.regs.get .rsi = t.regs.get .rsi
  right : s.regs.get .rdx = t.regs.get .rdx
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem SamePublic.layout {s t : Cpu} (h : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp6Mul.X86_64.layout
  rw [h.sp, h.dst, h.left, h.right]

private theorem replay_observations {s t : Cpu} {a : Authority} {base : Val}
    {ops : List Instr} {e : List Event}
    (path : Replay decoder x86Instructions base a s ops e t) (shape : ops.all wrapperShape = true) :
    e = observations ops s := by
  induction path with
  | nil => rfl
  | @step s _ i tail events data _ _ _ seen _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at shape
    have access : Crypto.BlsFpNeg.X86_64.localAccesses s i = ctrAccesses s i := by
      cases i with | mk op len =>
        cases op <;> simp [wrapperShape] at shape
        all_goals rfl
    rw [access] at seen
    simp only [observations, seen, Option.getD_some, ih shape.2]

private theorem replay_result {s t : Cpu} {a : Authority} {base : Val}
    {ops : List Instr} {e : List Event}
    (path : Replay decoder x86Instructions base a s ops e t) :
    t = Crypto.ChaCha20.X86_64.execute ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

private theorem arg_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (arguments site) s = observations (arguments site) t := by
  rcases site with ⟨i, op⟩
  cases op <;> simp (config := {decide := true}) [arguments, Operation.inputs, address, observations, ctrAccesses,
    lea_reg, ls, lt, pc, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem argument_length {pos offset : Nat} {site : Site} {rest : List (Site × Nat)}
    (cert : checkStages pos ((site, offset) :: rest) = true) : pos + argumentBytes site = offset := by
  simp only [checkStages, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at cert
  exact cert.1.1.1

private theorem dispatch_public {start other s t argsA argsB childA childB : Cpu}
    {site : Site} {off : Nat} {a b : Authority} {e f : List Event}
    (same : SamePublic start other) (pc : s.rip = t.rip)
    (one : Dispatched start s argsA childA site off a e)
    (two : Dispatched other t argsB childB site off b f) : e = f := by
  obtain ⟨headA, runA, rfl⟩ := one.trace
  obtain ⟨headB, runB, rfl⟩ := two.trace
  have shape : (arguments site).all wrapperShape = true := by rcases site with ⟨i, op⟩; cases op <;> rfl
  have boundsA := prepare site s one.beforeLive
  have boundsB := prepare site t two.beforeLive
  have argsPC : argsA.rip = argsB.rip := by
    rw [show argsA = callArguments site s from replay_result runA,
      show argsB = callArguments site t from replay_result runB, boundsA.pc, boundsB.pc, pc]
  have argsSP : argsA.regs.get .rsp = argsB.regs.get .rsp := by
    rw [one.pointers.work, two.pointers.work, same.layout]
  rw [replay_observations runA shape, replay_observations runB shape, arg_public site pc one.beforeLive two.beforeLive]
  simp only [callEvent, argsPC, argsSP]

private theorem child_public {start other s t argsA argsB childA childB : Cpu}
    {site : Site} {off : Nat} {a b : Authority} {headA headB e f : List Event}
    (same : SamePublic start other)
    (one : Dispatched start s argsA childA site off a headA)
    (two : Dispatched other t argsB childB site off b headB)
    (u : ChildTrace childA a site.operation e) (v : ChildTrace childB b site.operation f) : e = f := by
  have pc : childA.rip = childB.rip := by
    rw [one.entry.pc, two.entry.pc]
    simp only [callee, anchor, same.pc]
  have sp : childA.regs.get .rsp = childB.regs.get .rsp := by
    rw [one.entry.stack, two.entry.stack, same.layout]
  have dst : childA.regs.get .rdi = childB.regs.get .rdi := by
    rw [one.entry.output, two.entry.output, same.layout]
  have lhs : childA.regs.get .rsi = childB.regs.get .rsi := by
    rw [one.entry.first, two.entry.first, same.layout]
  have rhs (x : Operand) (present : Operation.secondArg site.operation = some x) :
      childA.regs.get .rdx = childB.regs.get .rdx := by
    rw [one.entry.second x present, two.entry.second x present, same.layout]
  have link : childA.mem.readSize .q (childA.regs.get .rsp) =
      childB.mem.readSize .q (childB.regs.get .rsp) := by
    rw [one.continuation, two.continuation, same.pc]
  rcases site with ⟨i, op⟩
  cases u with
  | multiply x =>
    cases v with
    | multiply y =>
      obtain ⟨baseA, p, ps, px⟩ := x
      obtain ⟨baseB, q, qs, qx⟩ := y
      have bases : baseB = baseA := q.pc.symm.trans ((congrArg Cpu.rip qs).trans
        (pc.symm.trans ((congrArg Cpu.rip ps).symm.trans p.pc)))
      subst baseB
      apply BlsFp2Mul.X86_64.public_trace p q _ px qx
      rw [ps, qs]
      exact ⟨pc, sp, dst, lhs, rhs _ rfl, link⟩
  | addition bnd x =>
    cases v with
    | addition bnd' y => exact BlsFp2Add.X86_64.public_trace x y bnd bnd' ⟨pc, sp, dst, lhs, rhs _ rfl, link⟩
  | subtract bnd x =>
    cases v with
    | subtract bnd' y => exact BlsFp2Sub.X86_64.public_trace x y bnd bnd' ⟨pc, sp, dst, lhs, rhs _ rfl, link⟩
  | nonresidue bnd x =>
    cases v with
    | nonresidue bnd' y => exact BlsFp2MulNr.X86_64.public_trace x y bnd bnd' ⟨pc, sp, dst, lhs, link⟩

theorem stages_public {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    {sites : List (Site × Nat)} {currA currB : Cpu} {e f : List Event}
    (one : StagesTrace s a currA sites e) (two : StagesTrace t b currB sites f) : e = f := by
  induction one generalizing currB f with
  | nil => cases two; rfl
  | cons _ posA pcA certA dA subA _ ih =>
    cases two with
    | cons _ posB pcB certB dB subB tailB =>
      have pos : posA = posB := Nat.add_right_cancel
        ((argument_length certA).trans (argument_length certB).symm)
      have pc := pcA.trans (by rw [pos, same.pc, ← pcB])
      rw [dispatch_public same pc dA dB, child_public same dA dB subA subB, ih tailB]

open Crypto.AES128CTR.X86_64 (observations_append caller_enter_public caller_return_public)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state enteredCaller)
open Crypto.BlsFp2Neg.X86_64 (move move_effect)
open Crypto.HMACSHA256.X86_64 (returnCode)

private theorem capture_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    observations capture s = observations capture t := by
  rw [capture, observations_append, observations_append,
    caller_enter_public 776#64 7 same.pc same.sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have one := entered_caller_state s 776#64 7
  have two := entered_caller_state t 776#64 7
  have pc : (enteredCaller s 776#64 7).rip = (enteredCaller t 776#64 7).rip := by
    rw [one.2.1, two.2.1, same.pc]
  have moves (q : Cpu) (live : q.ms = none) :
      observations [Crypto.BlsFpMul.X86_64.mov .rbx .rdi, Crypto.BlsFpMul.X86_64.mov .rbp .rsi,
        Crypto.BlsFpMul.X86_64.mov .r12 .rdx] q =
      [(q.rip, Crypto.BlsFpMul.X86_64.mov .rbx .rdi, []),
       (q.rip + 3#64, Crypto.BlsFpMul.X86_64.mov .rbp .rsi, []),
       (q.rip + 6#64, Crypto.BlsFpMul.X86_64.mov .r12 .rdx, [])] := by
    change observations [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx] q = _
    simp only [observations]
    rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live)]
    simp only [BitVec.add_assoc]
    rfl
  rw [moves _ (one.1.trans ls), moves _ (two.1.trans lt), pc]

private theorem copy_args_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations copyArgs s = observations copyArgs t := by
  simp (config := {decide := true}) [copyArgs, address, observations, ctrAccesses, lea_reg, ls, lt, pc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
private theorem tail_public {baseA baseB : Val} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) {s t : Cpu} (pc : s.rip = t.rip)
    (ps : Pointers a.cpu s) (pt : Pointers b.cpu t) (ls : s.ms = none) (lt : t.ms = none) :
    observations (copyArgs ++ copy ++ returnCode 776#64 7) s =
      observations (copyArgs ++ copy ++ returnCode 776#64 7) t := by
  have readyS := copy_ready ps ls
  have readyT := copy_ready pt lt
  have effectsS := own_copy_effect a ps ls
  have effectsT := own_copy_effect b pt lt
  have copiedPC : (copied s).rip = (copied t).rip := by rw [effectsS.pc, effectsT.pc, pc]
  have copiedSP : (copied s).regs.get .rsp = (copied t).regs.get .rsp := by
    rw [effectsS.savedSp, effectsT.savedSp, same.layout]
  simp only [observations_append, copy_args_public pc ls lt]
  change observations copyArgs t ++ (observations copy (atCopy s) ++ observations (returnCode 776#64 7) (copied s)) =
    observations copyArgs t ++ (observations copy (atCopy t) ++ observations (returnCode 776#64 7) (copied t))
  rw [caller_return_public 776#64 7 copiedPC copiedSP effectsS.alive effectsT.alive]
  have shape : copy.all BlsFp2Mul.X86_64.wrapperShape = true := by decide +kernel
  rw [BlsFp2Mul.X86_64.copy_observations shape, BlsFp2Mul.X86_64.copy_observations shape]
  have code : copy = BlsG1Neg.X86_64.copySequence 36 := by decide +kernel
  rw [code, BlsG1Neg.X86_64.copy_sequence_events 36 _ readyS.alive,
    BlsG1Neg.X86_64.copy_sequence_events 36 _ readyT.alive]
  rw [show (atCopy s).regs.get .rcx = _ from readyS.source,
    show (atCopy t).regs.get .rcx = _ from readyT.source,
    show (atCopy s).regs.get .rdx = _ from readyS.target,
    show (atCopy t).regs.get .rdx = _ from readyT.target, readyS.pc, readyT.pc, pc, same.layout]

set_option maxRecDepth 15000 in
theorem public_trace {baseA baseB : Val} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) {outA outB : Cpu} {e f : List Event}
    (one : Transcript a.cpu outA a.authority e) (two : Transcript b.cpu outB b.authority f) : e = f := by
  obtain ⟨hA, mA, tA, s, entryA, stageA, tailA, pcA, ptrA, liveA, _, rfl⟩ := one.route
  obtain ⟨hB, mB, tB, t, entryB, stageB, tailB, pcB, ptrB, liveB, _, rfl⟩ := two.route
  have entryShape : capture.all BlsFp2Mul.X86_64.wrapperShape = true := by decide +kernel
  have exitShape : (copyArgs ++ copy ++ returnCode 776#64 7).all
      BlsFp2Mul.X86_64.wrapperShape = true := by decide +kernel
  have pc : s.rip = t.rip := by rw [pcA, pcB, same.pc]
  rw [BlsFp2Mul.X86_64.wrapper_observation entryA entryShape,
    BlsFp2Mul.X86_64.wrapper_observation entryB entryShape, capture_public same a.live b.live,
    stages_public same stageA stageB, BlsFp2Mul.X86_64.wrapper_observation tailA exitShape,
    BlsFp2Mul.X86_64.wrapper_observation tailB exitShape, tail_public a b same pc ptrA ptrB liveA liveB]

end Crypto.BlsFp6Mul.X86_64
