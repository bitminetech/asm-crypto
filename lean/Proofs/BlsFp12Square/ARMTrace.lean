import Proofs.BlsFp12Square.ARMSerial
import Proofs.BlsFp6Mul.ARMTraceTail
import Proofs.BlsFp2Mul.ARMTraceExact
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp12Square.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_pc view_reg)
open Crypto.Poly1305.ARM64 (Replay call_state addImm reserveLocals callerEnter)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)
open Crypto.HMACSHA256.ARM64
  (decodedEvents decodedEvents_append save_code_events enter_code enteredState frameEnterEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  result : s.readReg64 .x0 = t.readReg64 .x0
  left : s.readReg64 .x1 = t.readReg64 .x1
  lr : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : Arm64.State} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp12Square.ARM64.layout
  rw [same.result, same.left, same.sp, show stack s = stack t by unfold stack; rw [same.sp]]

theorem observed {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay image s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

def quiet (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private theorem moves_events (s : Arm64.State) :
    decodedEvents [move .x19 .x0, move .x20 .x1] s =
      [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp] := by
  simp (config := {decide := true}) [quiet, decodedEvents, instructionObservation, dataAccesses,
    move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem reserve_observation (s : Arm64.State) :
    instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp 864) s =
      ⟨s.pc, s.pc+4#64, s.sp, s.sp-864#64, []⟩ := by
  simp [instructionObservation, dataAccesses, Crypto.Poly1305.ARM64.subImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
  exact addWithCarry64_sub s.sp 864#64

theorem capture_events {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
      [⟨base + 28#64, base + 32#64, c.cpu.sp - 96#64, (layout c.cpu).scratch, []⟩,
       quiet (base + 32#64) (layout c.cpu).scratch, quiet (base + 36#64) (layout c.cpu).scratch] := by
  rw [capture, callerEnter, List.append_assoc, decodedEvents_append,
    save_code_events _ _ c.stackAligned c.saveAligned (frame_write c),
    enter_code _ _ c.stackAligned c.saveAligned (frame_write c)]
  let q := enteredState c.cpu 96#64
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    (instructionObservation (Crypto.Poly1305.ARM64.subImm .sp .sp 864) q ::
      decodedEvents [move .x19 .x0, move .x20 .x1]
        (Crypto.ChaCha20.ARM64.execute (Crypto.Poly1305.ARM64.subImm .sp .sp 864) q)) = _
  rw [reserve_observation, Crypto.Poly1305.ARM64.reserve_locals, moves_events]
  have pc : q.pc = base + 28#64 := congrArg (· + 28#64) c.pc
  have sp : q.sp = c.cpu.sp - 96#64 := rfl
  have allocated : (reserveLocals q 864).sp = (layout c.cpu).scratch := by
    change c.cpu.sp - 96#64 - 864#64 = c.cpu.sp - 960#64
    bv_omega
  have setup : (reserveLocals q 864).pc = base + 32#64 := by
    change q.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have work : q.sp - 864#64 = (layout c.cpu).scratch := allocated
  rw [c.pc, work, pc, sp, setup, allocated]
  simp only [BitVec.add_assoc, show 28#64 + 4#64 = 32#64 from rfl,
    show 32#64 + 4#64 = 36#64 from rfl, show 32#64 + 8#64 = 40#64 from rfl]

private theorem add_observation (s : Arm64.State) (r : Fin 3) (src : Arm64.Reg) (off : Nat) :
    instructionObservation
      (addImm (.gpr (BitVec.ofNat 5 r.val)) src off) s = quiet s.pc s.sp := by
  fin_cases r <;>
    simp (config := {decide := true}) [quiet, instructionObservation, dataAccesses, addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC]

private theorem arguments_observation (site : Site) (i : Arm64.Instr) (member : i ∈ arguments site)
    (s : Arm64.State) : instructionObservation i s = quiet s.pc s.sp := by
  rcases site with ⟨dst, op⟩
  have head (t : Arm64.State) : instructionObservation (outputInstr dst) t = quiet t.pc t.sp := by
    cases dst
    · exact add_observation t 0 .sp _
    · exact add_observation t 0 .x19 _
  have first (a : Operand) : instructionObservation (addImm .x1 (baseReg a) a.offset) s = quiet s.pc s.sp :=
    add_observation s 1 _ _
  have second (a : Operand) : instructionObservation (addImm .x2 (baseReg a) a.offset) s = quiet s.pc s.sp :=
    add_observation s 2 _ _
  cases op <;> simp only [arguments, Operation.inputs, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals rcases member with rfl | rfl | rfl
  all_goals first | exact head s | exact first _ | exact second _

private theorem argue_public (site : Site) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (arguments site) s = decodedEvents (arguments site) t := by
  have run (code : List Arm64.Instr) (onlyArgs : ∀ i ∈ code, i ∈ arguments site) (s t : Arm64.State)
      (pc : s.pc = t.pc) (sp : s.sp = t.sp) : decodedEvents code s = decodedEvents code t := by
    induction code generalizing s t with
    | nil => rfl
    | cons op rest ih =>
      have left := arguments_observation site op (onlyArgs op List.mem_cons_self) s
      have right := arguments_observation site op (onlyArgs op List.mem_cons_self) t
      have nextPC := (congrArg InstructionObservation.nextPC left).trans
        ((congrArg (· + 4#64) pc).trans (congrArg InstructionObservation.nextPC right).symm)
      have nextSP := (congrArg InstructionObservation.nextSP left).trans
        (sp.trans (congrArg InstructionObservation.nextSP right).symm)
      simp only [decodedEvents, left, right, pc, sp]
      exact congrArg (List.cons (quiet t.pc t.sp))
        (ih (fun i h => onlyArgs i (List.mem_cons_of_mem _ h)) _ _ nextPC nextSP)
  exact run _ (fun _ h => h) s t pc sp

private structure ChildPublic (s t : Arm64.State) extends SamePublic s t : Prop where
  right : s.readReg64 .x2 = t.readReg64 .x2

private theorem shared_binary {s t : Arm64.State} (same : ChildPublic s t) :
    PublicRegisters (publicArgsFor 16 false) s t := by
  refine ⟨same.pc, same.sp, ?_⟩
  intro r h
  change r ∈ ([0,1,2,30] : List (BitVec 5)) at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact same.result
  · exact same.left
  · exact same.right
  · exact same.lr

private theorem shared_mul {s t : Arm64.State} {sc rc : Crypto.Baseline.BorrowScope}
    (same : ChildPublic s t) : BlsFp6Mul.ARM64.SamePublic (view sc s) (view rc t) := by
  exact ⟨same.pc, same.sp,
    (view_reg _ _ _).trans (same.result.trans (view_reg _ _ _).symm),
    (view_reg _ _ _).trans (same.left.trans (view_reg _ _ _).symm),
    (view_reg _ _ _).trans (same.right.trans (view_reg _ _ _).symm),
    (view_reg _ _ _).trans (same.lr.trans (view_reg _ _ _).symm)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem child_public {base : Word} {op : Operation} {s t outS outT : Arm64.State}
    {a b : List InstructionObservation} (same : ChildPublic s t)
    (one : ChildTrace base s outS op a) (two : ChildTrace base t outT op b) : a = b := by
  cases one with
  | multiply c native shaped observed =>
    cases two with
    | multiply d other shaped' observed' =>
      have leftPC : c.cpu.pc = s.pc  := (congrArg Arm64.State.pc shaped).trans (view_pc _ _)
      have rightPC : d.cpu.pc = t.pc  := (congrArg Arm64.State.pc shaped').trans (view_pc _ _)
      have baseEq := c.pc.symm.trans (leftPC.trans (same.pc.trans (rightPC.symm.trans d.pc)))
      cases baseEq
      apply BlsFp6Mul.ARM64.transcript_public c d _ observed observed'
      rw [shaped, shaped']
      exact shared_mul same
  | add walk => cases two with
    | add other => exact trace_of_public_for walk other (shared_binary same) (by decide +kernel)
  | subtract walk => cases two with
    | subtract other => exact trace_of_public_for walk other (shared_binary same) (by decide +kernel)
  | rotate boundary path => cases two with
    | rotate boundary' path' =>
      have route : BlsFp6MulV.ARM64.Route s.pc t _ := same.pc.symm ▸ path'
      exact BlsFp6MulV.ARM64.public_trace boundary boundary'
        ⟨same.pc, same.sp, same.left, same.result, same.lr⟩ path route

private theorem rotate_count {base : Word} {s : Arm64.State} {trace : BlsFp6MulV.ARM64.Trace}
    (route : BlsFp6MulV.ARM64.Route base s trace) : (trace.events s).length = 164 := by
  have child := route.child.route
  simp only [BlsFp6MulV.ARM64.Trace.events, BlsFp2MulNr.ARM64.Trace.events, List.length_append,
    List.length_singleton, route.entry.event_count, route.finish.event_count, child.start.event_count,
    child.subPath.event_count, child.args.event_count, child.addPath.event_count, child.finish.event_count]
  decide +kernel

def childCount : Operation → Nat
  | .multiply .. => BlsFp6Mul.ARM64.stepsBound
  | .add .. => BlsFp6Add.ARM64.code.length
  | .subtract .. => BlsFp6Sub.ARM64.code.length
  | .rotate .. => 164

theorem child_count {base : Word} {op : Operation} {s out : Arm64.State}
    {events : List InstructionObservation} (walk : ChildTrace base s out op events) :
    events.length = childCount op := by
  cases walk with
  | multiply _ _ _ t => exact BlsFp6Mul.ARM64.transcript_count t
  | add walk | subtract walk => exact walk.event_count
  | rotate _ walk => exact rotate_count walk

private theorem same_dispatch {base : Word} {s t curr next : Arm64.State} {site : Site} {offset : Nat}
    {a b : List InstructionObservation} (same : SamePublic s t) (pc : curr.pc = next.pc)
    (pa : Pointers s curr) (pb : Pointers t next)
    (one : Dispatch base s curr site offset a) (two : Dispatch base t next site offset b) :
    a = b := by
  obtain ⟨x, oneArgs, rfl⟩ := one.trace
  obtain ⟨y, twoArgs, rfl⟩ := two.trace
  have sp : curr.sp = next.sp := by rw [pa.work, pb.work, same.layout]
  have ea := arguments_effect site curr
  have eb := arguments_effect site next
  have events := argue_public site pc sp
  apply congrArg₂ List.append
  · rw [observed oneArgs, observed twoArgs]
    exact events
  · apply congrArg (fun e => [e])
    exact call_observation_public _ (ea.pc.trans (by rw [pc, ← eb.pc]))
      (ea.stack.trans (sp.trans eb.stack.symm))

private theorem same_entry {base : Word} {s t curr next : Arm64.State} {site : Site} {offset : Nat}
    {a b : List InstructionObservation} (same : SamePublic s t)
    (one : Dispatch base s curr site offset a) (two : Dispatch base t next site offset b)
    (binary : Operation.secondArg site.operation ≠ none) :
    ChildPublic (entered site offset curr) (entered site offset next) := by
  refine ⟨⟨one.located.pc.trans two.located.pc.symm, ?_, ?_, ?_, one.link.trans two.link.symm⟩, ?_⟩
  · rw [one.located.stack, two.located.stack, same.layout]
  · rw [one.located.output, two.located.output, same.layout]
  · rw [one.located.first, two.located.first, same.layout]
  · cases h : Operation.secondArg site.operation with
    | none => exact False.elim (binary h)
    | some operand => rw [one.located.second operand h, two.located.second operand h, same.layout]

private theorem one_child_public {base : Word} {s t curr next u v : Arm64.State}
    {site : Site} {offset : Nat} {a b x y : List InstructionObservation}
    (same : SamePublic s t) (one : Dispatch base s curr site offset a)
    (two : Dispatch base t next site offset b) (first : ChildTrace base (entered site offset curr) u site.operation x)
    (second : ChildTrace base (entered site offset next) v site.operation y) : x = y := by
  rcases site with ⟨i, op⟩
  cases op with
  | multiply a b => exact child_public (same_entry same one two (by intro none; cases none)) first second
  | add a b => exact child_public (same_entry same one two (by intro none; cases none)) first second
  | subtract a b => exact child_public (same_entry same one two (by intro none; cases none)) first second
  | rotate a =>
    cases first with
    | rotate boundary walk =>
      cases second with
      | rotate boundary' walk' =>
        have sameRotate : BlsFp6MulV.ARM64.SamePublic _ _ :=
          ⟨one.located.pc.trans two.located.pc.symm,
            by rw [one.located.stack, two.located.stack, same.layout],
            by rw [show BlsFp2MulNr.ARM64.input (entered ⟨i, .rotate a⟩ offset curr) = _ from one.located.first,
              show BlsFp2MulNr.ARM64.input (entered ⟨i, .rotate a⟩ offset next) = _ from two.located.first, same.layout],
            by rw [show BlsFp2MulNr.ARM64.output (entered ⟨i, .rotate a⟩ offset curr) = _ from one.located.output,
              show BlsFp2MulNr.ARM64.output (entered ⟨i, .rotate a⟩ offset next) = _ from two.located.output, same.layout],
            one.link.trans two.link.symm⟩
        have route : BlsFp6MulV.ARM64.Route (entered ⟨i, .rotate a⟩ offset curr).pc
            (entered ⟨i, .rotate a⟩ offset next) _ := sameRotate.pc.symm ▸ walk'
        exact BlsFp6MulV.ARM64.public_trace boundary boundary' sameRotate walk route

theorem stages_public {base : Word} {s t curr next : Arm64.State} {sites : List (Site × Nat)}
    {x y : List InstructionObservation} (same : SamePublic s t)
    (one : StagesTrace base s curr sites x) (two : StagesTrace base t next sites y) : x = y := by
  induction one generalizing next y with
  | nil => cases two; rfl
  | @cons curr child site offset rest arg childEvents more pointers i pc cert call path tail ih =>
    cases two with
    | cons ptr j pc' cert' call' path' tail' =>
      have eq : i = j := by
        simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at cert cert'
        exact cert.1.1.1.trans cert'.1.1.1.symm
      have sharedPC := pc.trans (eq.symm ▸ pc'.symm)
      rw [same_dispatch same sharedPC pointers ptr call call',
        one_child_public same call call' path path', ih tail']

def stagesCount (sites : List (Site × Nat)) : Nat :=
  (sites.map (fun (site, _) => (arguments site).length + 1 + childCount site.operation)).sum

theorem stages_count {base : Word} {initial s : Arm64.State} {sites : List (Site × Nat)}
    {events : List InstructionObservation} (trace : StagesTrace base initial s sites events) :
    events.length = stagesCount sites := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ call child _ ih =>
    obtain ⟨args, path, rfl⟩ := call.trace
    simp only [List.length_append, List.length_singleton, path.event_count, child_count child, ih,
      stagesCount, List.map_cons, List.sum_cons, Nat.add_assoc]

end Crypto.BlsFp12Square.ARM64
