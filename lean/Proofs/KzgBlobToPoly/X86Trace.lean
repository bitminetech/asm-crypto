import Proofs.KzgBlobToPoly.X86Finish
import Proofs.X25519Mul.X86Public
import Proofs.KzgFrFromBytes.X86Trace

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.Kzg.FrMul.X86_64 (Inputs PublicPointers public_trace)

private def agreesWithScalar (i : Instr) : Bool :=
  match i.op with
  | .un .neg .q (.reg .rax false) => false
  | _ => true

private theorem accesses_scalar (s : Cpu) (i : Instr) (h : agreesWithScalar i = true) :
    Crypto.BlsFpNeg.X86_64.localAccesses s i = Crypto.Poly1305.X86_64.localAccesses s i := by
  unfold agreesWithScalar at h
  unfold Crypto.BlsFpNeg.X86_64.localAccesses
  split at h <;> simp_all

theorem scalar_events (ops : List Instr) (s : Cpu) (check : ops.all agreesWithScalar = true) :
    wrapperEvents ops s = publicEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at check
    simp only [wrapperEvents, publicEvents, accesses_scalar s i check.1, ih _ check.2]

theorem test_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    wrapperEvents testIndex s = wrapperEvents testIndex t := by
  let cmp := Crypto.KzgBitReversal.X86_64.compare .r13 .r12
  let branch : Instr := ⟨.jcc .ae 30#64, 2⟩
  change [(s.rip, cmp, []), ((step cmp s).rip, branch, [])] =
    [(t.rip, cmp, []), ((step cmp t).rip, branch, [])]
  rw [show step cmp s = _ from Crypto.KzgBitReversal.X86_64.compare_effect s .r13 .r12 liveS,
    show step cmp t = _ from Crypto.KzgBitReversal.X86_64.compare_effect t .r13 .r12 liveT]
  simp only [pc]

theorem latch_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    wrapperEvents increment s = wrapperEvents increment t := by
  let add : Instr := ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩
  let jump : Instr := ⟨.jmp (.rel (-35#64)), 2⟩
  change [(s.rip, add, []), ((step add s).rip, jump, [])] =
    [(t.rip, add, []), ((step add t).rip, jump, [])]
  have placed (u : Cpu) (live : u.ms = none) : (step add u).rip = u.rip + 4#64 := by
    dsimp only [add]
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
    rfl
  rw [placed s liveS, placed t liveT, pc]

theorem arguments_public {s t : Cpu} (pc : s.rip = t.rip) (liveS : s.ms = none) (liveT : t.ms = none) :
    argumentEvents s = argumentEvents t := by
  have one (u : Cpu) (live : u.ms = none) :
      (moved u).rip = u.rip + 3#64 ∧ (moved u).ms = none :=
    ⟨congrArg Cpu.rip (move_effect u .rdi .r13 live), (congrArg Cpu.ms (move_effect u .rdi .r13 live)).trans live⟩
  have first := one s liveS
  have second := one t liveT
  let a := step scaleIndex (moved s)
  let b := step scaleIndex (moved t)
  have aPC : a.rip = (moved s).rip + 4#64 := (scale_fields _ first.2).2.1
  have bPC : b.rip = (moved t).rip + 4#64 := (scale_fields _ second.2).2.1
  have shared : a.rip = b.rip := by rw [aPC, bPC, first.1, second.1, pc]
  have tail :
      wrapperEvents argumentTail a = wrapperEvents argumentTail b := by
    rw [scalar_events argumentTail a (by decide +kernel), scalar_events argumentTail b (by decide +kernel)]
    apply pure_observe _ (by decide +kernel) shared (arguments_fields s liveS).2.2.2 (arguments_fields t liveT).2.2.2
    intro i member u
    simp only [argumentTail, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  change ([(s.rip, move .rdi .r13, [])] ++ [((moved s).rip, scaleIndex, [])]) ++
      wrapperEvents argumentTail a = _
  rw [show argumentEvents t =
    ([(t.rip, move .rdi .r13, [])] ++ [((moved t).rip, scaleIndex, [])]) ++
      wrapperEvents argumentTail b from rfl, pc, first.1, second.1, pc, tail]

open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrFromDigest (digestAt)

structure SamePublic {base : Val} (c d : Invocation base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  output : c.cpu.regs.get .rdx = d.cpu.regs.get .rdx
  input : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
  countPointer : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
  count : c.n = d.n
  link : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)
  encodings : inputs c = inputs d

theorem SamePublic.outputs {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    outputs c = outputs d := congrArg writtenPrefix same.encodings

private theorem Parser.Trace.matched {base : Val} {a b : Crypto.Kzg.FrFromBytes.X86_64.Invocation base}
    (same : Crypto.Kzg.FrFromBytes.X86_64.SamePublic a b)
    {left right : List Event} (one : Parser.Trace a left) (two : Parser.Trace b right) :
    left = right := by
  cases one with
  | accept ok trace =>
    cases two with
    | accept okB other => exact Crypto.Kzg.FrFromBytes.X86_64.public_accept same ok okB trace other
    | reject noB _ => exact (noB ((Crypto.Kzg.FrFromBytes.X86_64.public_valid same).mp ok)).elim
  | reject no trace =>
    cases two with
    | accept okB _ => exact (no ((Crypto.Kzg.FrFromBytes.X86_64.public_valid same).mpr okB)).elim
    | reject noB other => exact Crypto.Kzg.FrFromBytes.X86_64.public_reject same no noB trace other

private theorem preparation_matched {base : Val} {c d : Invocation base} {s t : Cpu} {i : Nat}
    (same : SamePublic c d) (left : Cursor c s i) (right : Cursor d t i) (inside : i < c.n) :
    preparationTrace s = preparationTrace t := by
  have target : canonical (base + 61#64) = true := canonical_site c .wrapper 61 (by decide +kernel)
  have insideB : i < d.n := same.count ▸ inside
  have samePC := left.pc.trans right.pc.symm
  have stack := left.stack.trans ((congrArg (· - 56#64) same.stack).trans right.stack.symm)
  have locate (q : Cpu) (pc : q.rip = base + 26#64) : q.rip + 35#64 = base + 61#64 := by
    rw [pc, BitVec.add_assoc]; rfl
  have gA := test_effect s left.live ((locate s left.pc).symm ▸ target)
  have gB := test_effect t right.live ((locate t right.pc).symm ▸ target)
  have pcA := test_pc left.pc left.live left.index left.count (Nat.le_of_lt inside) c.count_fits target
  have pcB := test_pc right.pc right.live right.index right.count (Nat.le_of_lt insideB) d.count_fits target
  rw [if_pos inside] at pcA
  rw [if_pos insideB] at pcB
  have argsA := arguments_fields (tested s) gA.2.2.2
  have argsB := arguments_fields (tested t) gB.2.2.2
  have callSP : (arguments (tested s)).regs.get .rsp = (arguments (tested t)).regs.get .rsp := by
    rw [argsA.1, argsB.1, gA.2.1, gB.2.1]
    simp [Regs.get_set_ne, stack]
  unfold preparationTrace
  rw [test_public samePC left.live right.live, arguments_public (pcA.trans pcB.symm) gA.2.2.2 gB.2.2.2,
    argsA.2.1, argsB.2.1, pcA, pcB, callSP]

theorem Iteration.matched {base : Val} {c d : Invocation base} {s t a b : Cpu} {i : Nat}
    {leftEvents rightEvents : List Event} (same : SamePublic c d)
    (left : Cursor c s i) (right : Cursor d t i) (inside : i < c.n)
    (progressA : Progress c s i) (progressB : Progress d t i)
    (one : Iteration c s a i leftEvents) (two : Iteration d t b i rightEvents) :
    leftEvents = rightEvents := by
  have far : i < d.n := same.count ▸ inside
  have x := prepare left inside progressA.resources
  have y := prepare right far progressB.resources
  obtain ⟨h, childLeft, traceA, eqLeft⟩ := one.observation
  obtain ⟨k, childRight, traceB, eqRight⟩ := two.observation
  have inputC : digestAt (byteView (callState base s).mem) ((callState base s).regs.get .rdi) =
      digestAt (byteView c.cpu.mem) (inputAt c i).base := by
    rw [x.point.input]
    apply digest_same (value_valid c.inputValid inside) (by change 32 ≤ 32; decide)
    intro p hit
    have fixed := value_inside c.inputValid inside p hit
    exact (x.path.keeps_unwritable p (c.input_unwritable p fixed)).trans (progressA.keptInput p fixed)
  have inputD : digestAt (byteView (callState base t).mem) ((callState base t).regs.get .rdi) =
      digestAt (byteView d.cpu.mem) (inputAt d i).base := by
    rw [y.point.input]
    apply digest_same (value_valid d.inputValid far) (by change 32 ≤ 32; decide)
    intro p hit
    have fixed := value_inside d.inputValid far p hit
    exact (y.path.keeps_unwritable p (d.input_unwritable p fixed)).trans (progressB.keptInput p fixed)
  have paired : Crypto.Kzg.FrFromBytes.X86_64.SamePublic (Parser.projected h) (Parser.projected k) := by
    refine ⟨x.point.stack.trans ((congrArg (· - 64#64) same.stack).trans y.point.stack.symm), ?_, ?_,
      x.point.link.trans y.point.link.symm, ?_⟩
    · change (callState base s).regs.get .rdi = (callState base t).regs.get .rdi
      rw [x.point.input, y.point.input]
      exact congrArg (· + BitVec.ofNat 64 (32 * i)) same.input
    · change (callState base s).regs.get .rsi = (callState base t).regs.get .rsi
      rw [x.point.output, y.point.output]
      exact congrArg (· + BitVec.ofNat 64 (32 * i)) same.output
    · have agreed := Option.some.inj ((inputs_lookup c inside).symm.trans
        ((congrArg (fun xs => xs[i]?) same.encodings).trans (inputs_lookup d far)))
      exact inputC.trans (agreed.trans inputD.symm)
  rw [eqLeft, eqRight, preparation_matched same left right inside, Parser.Trace.matched paired traceA traceB]

theorem success_matched {base : Val} {c d : Invocation base} {s t : Cpu} {i : Nat}
    (same : SamePublic c d) (left : Cursor c s i) (right : Cursor d t i) (done : i = c.n) :
    successfulTailTrace s = successfulTailTrace t := by
  have target : canonical (base + 61#64) = true := canonical_site c .wrapper 61 (by decide +kernel)
  have iD : i = d.n := done.trans same.count
  have one : (tested s).rip = base + 61#64 := by
    rw [test_pc left.pc left.live left.index left.count (by omega) c.count_fits target, if_neg (by omega : ¬i < c.n)]
  have two : (tested t).rip = base + 61#64 := by
    rw [test_pc right.pc right.live right.index right.count (by omega) d.count_fits target, if_neg (by omega : ¬i < d.n)]
  have obs (p : Cpu) : wrapperEvents [success] p = [(p.rip, success, [])] := rfl
  rw [successfulTailTrace, successfulTailTrace, test_public (left.pc.trans right.pc.symm) left.live right.live,
    obs, obs, one, two]

theorem failure_matched {s t : Cpu} (pc : s.rip = t.rip) (live : s.ms = none) (live' : t.ms = none) :
    failingTailTrace s = failingTailTrace t := by
  let op : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  let branch : Instr := ⟨.jcc .ne 11#64, 2⟩
  have next (u : Cpu) (active : u.ms = none) : (step op u).rip = u.rip + 3#64 := by
    simp [op, step, Cpu.stopped, active, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip]
  change [(s.rip, op, []), ((step op s).rip, branch, [])] =
    [(t.rip, op, []), ((step op t).rip, branch, [])]
  rw [next s live, next t live', pc]

theorem resume_matched {s t : Cpu} (pc : s.rip = t.rip) (live : s.ms = none) (live' : t.ms = none)
    (target : canonical (s.rip + 16#64) = true) (left : s.regs.get .rax = 0) (right : t.regs.get .rax = 0) :
    resumeTrace s = resumeTrace t := by
  have a := status_effect live target
  have b := status_effect live' (by rwa [← pc])
  have same : (checkedStatus s).rip = (checkedStatus t).rip := by
    rw [a.1, b.1, left, right, pc]
  rw [resumeTrace, resumeTrace, failure_matched pc live live', latch_public same a.2.2.2 b.2.2.2]

open Crypto.X25519.Mul.X86_64 (publicEvents_append linear_address)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem push_public (slots : List (GPR × Nat)) {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (slots.map pushInstruction ++ [reserveInstruction]) s =
      publicEvents (slots.map pushInstruction ++ [reserveInstruction]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, _, [])] = [(t.rip, _, [])]
    rw [pc]
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, publicEvents, call_push_step _ _ liveS, call_push_step _ _ liveT]
    have head : (s.rip, pushInstruction slot, (Crypto.Poly1305.X86_64.localAccesses s (pushInstruction slot)).getD []) =
        (t.rip, pushInstruction slot, (Crypto.Poly1305.X86_64.localAccesses t (pushInstruction slot)).getD []) := by
      change (s.rip, pushInstruction slot, [(⟨true, s.regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)]) =
        (t.rip, pushInstruction slot, [⟨true, t.regs.get .rsp - 8#64, 8⟩])
      rw [pc, stack]
    exact congrArg₂ List.cons head (ih liveS liveT (by simp only [saveRegister, pc])
      (by simp only [saveRegister, Regs.get_set_same, stack]))

private theorem entry_tail_public {s t : Cpu} (left : s.ms = none) (right : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rsi = t.regs.get .rsi) :
    publicEvents [move .rbx .rdx, move .rbp .rdi, countLoad, indexZero] s =
      publicEvents [move .rbx .rdx, move .rbp .rdi, countLoad, indexZero] t := by
  have one (u : Cpu) (live : u.ms = none) :
      publicEvents [move .rbx .rdx, move .rbp .rdi, countLoad, indexZero] u =
        [(u.rip, move .rbx .rdx, []), (u.rip + 3#64, move .rbp .rdi, []),
          (u.rip + 6#64, countLoad, [⟨false, u.regs.get .rsi, 8⟩]),
          (u.rip + 9#64, indexZero, [])] := by
    have moves := entry_moves u live
    change step countLoad (step (move .rbp .rdi) (step (move .rbx .rdx) u)) = cursors u at moves
    simp only [publicEvents, moves]
    rw [move_effect u .rbx .rdx live, move_effect _ .rbp .rdi (by exact live)]
    simp (config := {decide := true}) [countLoad, cursors, indexZero, move,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, BitVec.add_assoc]
  rw [one s left, one t right, pc, ptr]

set_option maxHeartbeats 2000000 in
theorem entry_matched {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    wrapperEvents enter c.cpu = wrapperEvents enter d.cpu := by
  let body := saveSlots.map pushInstruction ++ [reserveInstruction]
  let tail := [move .rbx .rdx, move .rbp .rdi, countLoad, indexZero]
  have shape : enter = body ++ tail := rfl
  have frame (u : Cpu) (active : u.ms = none) : execute body u = reservedState u := by
    have pushed := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots u active
    change execute (saveSlots.map pushInstruction) u = _ at pushed
    rw [show body = saveSlots.map pushInstruction ++ [reserveInstruction] from rfl, execute_append, pushed]
    change step reserveInstruction _ = _
    rw [reserveInstruction, step_sub_reg_imm _ _ _ (by exact active), Value.writeView_q, Value.trunc_q]
    simp [Cpu.getReg, Flags.subResult, reservedState, Value.trunc_q]
  have bound : body.all (fun i => Crypto.Poly1305.X86_64.operationChecked i.op && Crypto.X86_64.linear i) = true := by decide +kernel
  have live (u : Cpu) (active : u.ms = none) : (execute body u).ms = none := by
    rw [frame u active]
    exact active
  have pc : c.cpu.rip = d.cpu.rip := c.pc.trans d.pc.symm
  have samePC : (execute body c.cpu).rip = (execute body d.cpu).rip := by
    rw [linear_address c.cpu body bound (live c.cpu c.live),
      linear_address d.cpu body bound (live d.cpu d.live), pc]
  have pointer : (execute body c.cpu).regs.get .rsi = (execute body d.cpu).regs.get .rsi := by
    rw [frame c.cpu c.live, frame d.cpu d.live, reserved_arg _ _ (by decide), reserved_arg _ _ (by decide)]
    exact same.countPointer
  have tailPublic : publicEvents tail (execute body c.cpu) = publicEvents tail (execute body d.cpu) :=
    entry_tail_public (live c.cpu c.live) (live d.cpu d.live) samePC pointer
  rw [scalar_events enter c.cpu (by decide +kernel), scalar_events enter d.cpu (by decide +kernel), shape,
    publicEvents_append body tail c.cpu, publicEvents_append body tail d.cpu]
  exact congrArg₂ List.append (push_public _ c.live d.live pc same.stack) tailPublic

theorem leave_matched {base : Val} {c d : Invocation base} {s t : Cpu} (same : SamePublic c d)
    (one : ExitPoint c s) (two : ExitPoint d t) : wrapperEvents leave s = wrapperEvents leave t := by
  rw [scalar_events leave s (by decide +kernel), scalar_events leave t (by decide +kernel)]
  have sp := one.stack.trans ((congrArg (· - 56#64) same.stack).trans two.stack.symm)
  exact return_public 8 one.live two.live (one.pc.trans two.pc.symm) sp

end Crypto.Kzg.BlobToPoly.X86_64
