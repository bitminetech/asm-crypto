import Proofs.Ed25519PointDecode.RISCV64ChildTrace

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk Replay ScheduledExecution CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode observePolyCode_length)
open Crypto.Ed25519.PointEncode.RISCV64 (idleSchedule widenTrace)

def fieldStageBound : Nat := Crypto.Ed25519.FePow.RISCV64.instructionBound + 8

private theorem route_count (i : Fin candidateStages.size) (s : CPU) :
    (observePolyCode (stageCode i) s).length ≤ 8 := by
  rw [observePolyCode_length]
  exact (show ∀ i : Fin candidateStages.size, (stageCode i).length ≤ 8 by decide +kernel) i

private theorem totalStageCount {head tail : List (List Access)} (first : head.length ≤ 8)
    (second : tail.length ≤ Crypto.Ed25519.FePow.RISCV64.instructionBound) :
    (head ++ tail).length ≤ fieldStageBound := by
  simp only [List.length_append, fieldStageBound]
  omega

private def idleEvent : AccessEvent := ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

private theorem idleAllowed (scope : BorrowScope) : EnvironmentAccess scope idleEvent :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem idleState {P : Addr → Prop} (tick : Nat) (s : CPU) :
    s.write ((idleSchedule P).advance tick s) = s := by cases s; rfl

private theorem serial {image : List (Array UInt8)} {base : Addr} {P : Addr → Prop} {tick : Nat}
    {s out : CPU} {ops : List Op} {events : List (List Access)}
    (ran : ScheduledExecution image base (idleSchedule P) tick s ops events out) :
    Replay image base s ops events out := by
  induction ran with
  | nil => exact .nil _
  | step fetched grants tail ih =>
    rw [idleState] at fetched grants ih ⊢
    exact .step fetched grants ih

theorem traceFrame {P : Addr → Prop} {s out : CPU} {events : List (List Access)}
    (path : BorrowedSailTrace P s events out) (area : BorrowScope)
    (owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess area (memoryEvent a))
    (p : Addr) (outside : ¬area.exclusive p) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step s out op events _ _ ih =>
    exact (ih (fun e seen => owned e (List.mem_cons_of_mem _ seen))).trans
      (Crypto.Ed25519.FePow.RISCV64.native_frame area s op
        (owned _ List.mem_cons_self) p outside)

private theorem liftChild {image : List (Array UInt8)} {base : Addr} {scope : BorrowScope}
    {s out : CPU} {ops : List Op} {events : List (List Access)}
    (path : Replay image base s ops events out)
    (text : CallerText image base (byteLength image + 2) s)
    (rights : ScopedPermissions scope s.mem)
    (rootRAM : ∀ p, scope.protected p → RAMWindow p 1)
    (even : base.toNat % 2 = 0) (packed : ∀ b ∈ image, ChunkPacked b)
    (valid : (image.all fun b => (decodeChunk b).any validPoly) = true)
    (decode : ∀ m n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n) :
    BorrowedSailTrace scope.protected s events out := by
  have code : CodeGrants image base s :=
    ⟨even, (allPerm_true_iff ..).mpr (fun i fit => (allPerm_true_iff ..).mp text.exec i (by omega))⟩
  have place : ChunkCodePlacement image base s.mem := ⟨text.ram, text.exec, packed⟩
  have held (j : Nat) (fit : j < byteLength image + 2) :=
    rights.exec _ ((allPerm_true_iff ..).mp text.exec j fit)
  have owned := path.borrowed_accesses rights
  exact BorrowedSailTrace.fromPolyReplay path text.loaded code place held rights
    (fun e seen a present data => data_window_of_scope (owned e seen a present) rootRAM data) valid decode

set_option maxRecDepth 16000 in
theorem multiplyStageSail {base : Addr} {scope : BorrowScope} {s : CPU}
    (i : Fin candidateStages.size) (selected : (stageAt i).call = .mul)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (even : s.pc.toNat % 2 = 0) (childEven : (base + BitVec.ofNat 64 mulOffset).toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : ScopedPermissions scope s.mem) (rootRAM : ∀ p, scope.protected p → RAMWindow p 1)
    (child : Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation (base + BitVec.ofNat 64 mulOffset))
    (entry : child.cpu = execute (stageCode i) s)
    (childText : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions
      (base + BitVec.ofNat 64 mulOffset) (byteLength Crypto.Ed25519.FeMul.RISCV64.instructions + 2) child.cpu) :
    ∃ out events, BorrowedSailTrace scope.protected s events out ∧ StageTrace base i s events ∧
      events.length ≤ fieldStageBound ∧
      Crypto.Ed25519.FeMul.RISCV64.Standard.Result child out ∧
      child.cpu.pc = base + BitVec.ofNat 64 mulOffset ∧
      out.pc = base + BitVec.ofNat 64 ((stageAt i).callPC + 4) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      ∀ p, ¬(Crypto.Ed25519.FeMul.RISCV64.callScope (base + BitVec.ofNat 64 mulOffset) child.cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  have route := stageSailPath i code pc even rights
  rw [← entry] at route
  have args := stage_argument_effect base i s pc
  rw [← entry] at args
  have childRights : ScopedPermissions scope child.cpu.mem := args.memory.symm ▸ rights
  have landing : child.cpu.pc = base + BitVec.ofNat 64 mulOffset := by
    rw [args.pc, selected]
    rfl
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, events, _, ran, count, result, owned⟩ :=
    Crypto.Ed25519.FeMul.RISCV64.Standard.scheduledMul child env
  have trace := liftChild (serial ran) childText childRights rootRAM childEven
    (by unfold ChunkPacked; decide +kernel)
    Crypto.Ed25519.FeMul.RISCV64.sail_valid Crypto.Ed25519.FeMul.RISCV64.sail_decode
  exact ⟨out, _, route.append trace,
    ⟨pc, ⟨_, selected.symm ▸ entry ▸ FieldTrace.mul (serial ran), rfl⟩⟩, totalStageCount (route_count i s) (Nat.le_trans count (by decide +kernel)), result, landing, result.returnPc.trans args.link,
    (result.saved 2#5 (by decide +kernel)).trans args.stack,
    (result.saved 8#5 (by decide +kernel)).trans args.output,
    (result.saved 9#5 (by decide +kernel)).trans args.sign,
    fun p away => (traceFrame trace _ owned p away).trans (congrArg (·.cells p) args.memory)⟩

set_option maxRecDepth 16000 in
theorem addStageSail {base : Addr} {scope : BorrowScope} {s : CPU}
    (i : Fin candidateStages.size) (selected : (stageAt i).call = .add)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (even : s.pc.toNat % 2 = 0) (childEven : (base + BitVec.ofNat 64 addOffset).toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : ScopedPermissions scope s.mem) (rootRAM : ∀ p, scope.protected p → RAMWindow p 1)
    (child : Crypto.Ed25519.Add.RISCV64.Standard.Invocation (base + BitVec.ofNat 64 addOffset))
    (entry : child.cpu = execute (stageCode i) s)
    (childText : CallerText Crypto.Ed25519.Add.RISCV64.instructions
      (base + BitVec.ofNat 64 addOffset) (byteLength Crypto.Ed25519.Add.RISCV64.instructions + 2) child.cpu) :
    ∃ out events, BorrowedSailTrace scope.protected s events out ∧ StageTrace base i s events ∧
      events.length ≤ fieldStageBound ∧
      Crypto.Ed25519.Add.RISCV64.Standard.Result child out ∧
      child.cpu.pc = base + BitVec.ofNat 64 addOffset ∧
      out.pc = base + BitVec.ofNat 64 ((stageAt i).callPC + 4) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      ∀ p, ¬(Crypto.Ed25519.Add.RISCV64.Standard.callScope (base + BitVec.ofNat 64 addOffset) child.cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  have route := stageSailPath i code pc even rights
  rw [← entry] at route
  have args := stage_argument_effect base i s pc
  rw [← entry] at args
  have childRights : ScopedPermissions scope child.cpu.mem := args.memory.symm ▸ rights
  have landing : child.cpu.pc = base + BitVec.ofNat 64 addOffset := by
    rw [args.pc, selected]
    rfl
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, a, b, d, phases, ran, count, result, owned⟩ := Crypto.Ed25519.Add.RISCV64.Standard.scheduledAdd child env
  have decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
      (fit : n < Crypto.Ed25519.Add.RISCV64.instructions.length) :
      ChunkImageDecodeAt polyInstruction decodeChunk Crypto.Ed25519.Add.RISCV64.instructions m n := by
    apply ed25519addDecodeAtStarts m profile n
    rw [← Option.some.inj ed25519addDecodeStartsComplete]
    exact List.mem_range.mpr fit
  have trace := liftChild (serial ran) childText childRights rootRAM childEven
    (by unfold ChunkPacked; decide +kernel) (by decide +kernel) decode
  exact ⟨out, _, route.append trace,
    ⟨pc, ⟨_, selected.symm ▸ entry ▸ FieldTrace.add phases, rfl⟩⟩, totalStageCount (route_count i s) (Nat.le_trans count (by decide +kernel)), result, landing, result.returnPc.trans args.link,
    (result.saved 2#5 (by decide +kernel)).trans args.stack,
    (result.saved 8#5 (by decide +kernel)).trans args.output,
    (result.saved 9#5 (by decide +kernel)).trans args.sign,
    fun p away => (traceFrame trace _ owned p away).trans (congrArg (·.cells p) args.memory)⟩

set_option maxRecDepth 16000 in
theorem subtractStageSail {base : Addr} {scope : BorrowScope} {s : CPU}
    (i : Fin candidateStages.size) (selected : (stageAt i).call = .sub)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (even : s.pc.toNat % 2 = 0) (childEven : (base + BitVec.ofNat 64 subOffset).toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : ScopedPermissions scope s.mem) (rootRAM : ∀ p, scope.protected p → RAMWindow p 1)
    (child : Crypto.Ed25519.Sub.RISCV64.Standard.Invocation (base + BitVec.ofNat 64 subOffset))
    (entry : child.cpu = execute (stageCode i) s)
    (childText : CallerText Crypto.Ed25519.Sub.RISCV64.instructions
      (base + BitVec.ofNat 64 subOffset) (byteLength Crypto.Ed25519.Sub.RISCV64.instructions + 2) child.cpu) :
    ∃ out events, BorrowedSailTrace scope.protected s events out ∧ StageTrace base i s events ∧
      events.length ≤ fieldStageBound ∧
      Crypto.Ed25519.Sub.RISCV64.Standard.Result child out ∧
      child.cpu.pc = base + BitVec.ofNat 64 subOffset ∧
      out.pc = base + BitVec.ofNat 64 ((stageAt i).callPC + 4) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      ∀ p, ¬(Crypto.Ed25519.Sub.RISCV64.Standard.callScope (base + BitVec.ofNat 64 subOffset) child.cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  have route := stageSailPath i code pc even rights
  rw [← entry] at route
  have args := stage_argument_effect base i s pc
  rw [← entry] at args
  have childRights : ScopedPermissions scope child.cpu.mem := args.memory.symm ▸ rights
  have landing : child.cpu.pc = base + BitVec.ofNat 64 subOffset := by
    rw [args.pc, selected]
    rfl
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, a, b, d, phases, ran, count, result, owned⟩ := Crypto.Ed25519.Sub.RISCV64.Standard.scheduledSub child env
  have decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
      (fit : n < Crypto.Ed25519.Sub.RISCV64.instructions.length) :
      ChunkImageDecodeAt polyInstruction decodeChunk Crypto.Ed25519.Sub.RISCV64.instructions m n := by
    open Crypto.Ed25519.Sub.RISCV64 in
    have all : edSubStarts0 ++ edSubStarts1 ++ edSubStarts2 ++ edSubStarts3 =
        List.range Crypto.Ed25519.Sub.RISCV64.instructions.length := by decide +kernel
    have hit := List.mem_range.mpr fit
    rw [← all] at hit
    rcases List.mem_append.mp hit with first | last
    · rcases List.mem_append.mp first with first | third
      · rcases List.mem_append.mp first with a | b
        · exact edSubDecodePart0 m profile _ a
        · exact edSubDecodePart1 m profile _ b
      · exact edSubDecodePart2 m profile _ third
    · exact edSubDecodePart3 m profile _ last
  have trace := liftChild (serial ran) childText childRights rootRAM childEven
    (by unfold ChunkPacked; decide +kernel) (by decide +kernel) decode
  exact ⟨out, _, route.append trace,
    ⟨pc, ⟨_, selected.symm ▸ entry ▸ FieldTrace.sub phases, rfl⟩⟩, totalStageCount (route_count i s) (Nat.le_trans count (by decide +kernel)), result, landing, result.returnPc.trans args.link,
    (result.saved 2#5 (by decide +kernel)).trans args.stack,
    (result.saved 8#5 (by decide +kernel)).trans args.output,
    (result.saved 9#5 (by decide +kernel)).trans args.sign,
    fun p away => (traceFrame trace _ owned p away).trans (congrArg (·.cells p) args.memory)⟩

set_option maxRecDepth 16000 in
theorem freezeStageSail {base : Addr} {scope : BorrowScope} {s : CPU}
    (i : Fin candidateStages.size) (selected : (stageAt i).call = .freeze)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (even : s.pc.toNat % 2 = 0) (childEven : (base + BitVec.ofNat 64 freezeOffset).toNat % 2 = 0)
    (code : CallerText linkedText base 590 s)
    (rights : ScopedPermissions scope s.mem) (rootRAM : ∀ p, scope.protected p → RAMWindow p 1)
    (child : Crypto.Ed25519.Freeze.RISCV64.Standard.Invocation (base + BitVec.ofNat 64 freezeOffset))
    (entry : child.cpu = execute (stageCode i) s)
    (childText : CallerText Crypto.Ed25519.Freeze.riscvInstructions
      (base + BitVec.ofNat 64 freezeOffset) (byteLength Crypto.Ed25519.Freeze.riscvInstructions + 2) child.cpu) :
    ∃ out events, BorrowedSailTrace scope.protected s events out ∧ StageTrace base i s events ∧
      events.length ≤ fieldStageBound ∧
      Crypto.Ed25519.Freeze.RISCV64.Standard.Result child out ∧
      child.cpu.pc = base + BitVec.ofNat 64 freezeOffset ∧
      out.pc = base + BitVec.ofNat 64 ((stageAt i).callPC + 4) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      ∀ p, ¬(Crypto.Ed25519.Freeze.RISCV64.Standard.callScope (base + BitVec.ofNat 64 freezeOffset) child.cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  have route := stageSailPath i code pc even rights
  rw [← entry] at route
  have args := stage_argument_effect base i s pc
  rw [← entry] at args
  have childRights : ScopedPermissions scope child.cpu.mem := args.memory.symm ▸ rights
  have landing : child.cpu.pc = base + BitVec.ofNat 64 freezeOffset := by
    rw [args.pc, selected]
    rfl
  let env : child.Environment := ⟨idleSchedule _, fun _ _ => idleEvent, fun _ _ => idleAllowed _⟩
  obtain ⟨out, a, b, phases, ran, count, result, owned⟩ := Crypto.Ed25519.Freeze.RISCV64.Standard.scheduledFreeze child env
  have decode (m : Machine) (n : Nat) (profile : DecodeProfile m)
      (fit : n < Crypto.Ed25519.Freeze.riscvInstructions.length) :
      ChunkImageDecodeAt polyInstruction decodeChunk Crypto.Ed25519.Freeze.riscvInstructions m n := by
    apply ed25519FreezeDecode m profile n
    rw [show ed25519FreezeStarts = List.range Crypto.Ed25519.Freeze.riscvInstructions.length by decide +kernel]
    exact List.mem_range.mpr fit
  have trace := liftChild (serial ran) childText childRights rootRAM childEven
    (by unfold ChunkPacked; decide +kernel) (by decide +kernel) decode
  exact ⟨out, _, route.append trace,
    ⟨pc, ⟨_, selected.symm ▸ entry ▸ FieldTrace.freeze phases, rfl⟩⟩, totalStageCount (route_count i s) (Nat.le_trans count (by decide +kernel)), result, landing, result.returnPc.trans args.link,
    (result.saved 2#5 (by decide +kernel)).trans args.stack,
    (result.saved 8#5 (by decide +kernel)).trans args.output,
    (result.saved 9#5 (by decide +kernel)).trans args.sign,
    fun p away => (traceFrame trace _ owned p away).trans (congrArg (·.cells p) args.memory)⟩

open Crypto.Ed25519.FePow.RISCV64 (Call scope fieldAt field_view serial_run restore_trace)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register view_pc)

set_option maxRecDepth 16000 in
theorem powerStageSail {base : Addr} {root : BorrowScope} {s : CPU}
    (i : Fin candidateStages.size) (selected : (stageAt i).call = .pow)
    (pc : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC) (even : s.pc.toNat % 2 = 0)
    (text : CallerText linkedText base 590 s) (rights : ScopedPermissions root s.mem)
    (child : Call (base + BitVec.ofNat 64 powOffset))
    (entry : child.cpu = execute (stageCode i) s)
    (inside : ∀ p, (scope (base + BitVec.ofNat 64 powOffset) child.cpu).protected p → root.protected p) :
    ∃ out events, BorrowedSailTrace root.protected s events out ∧ StageTrace base i s events ∧
      events.length ≤ fieldStageBound ∧
      child.cpu.pc = base + BitVec.ofNat 64 powOffset ∧
      out.pc = base + BitVec.ofNat 64 ((stageAt i).callPC + 4) ∧ out.reg 10#5 = 0#64 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      fieldAt out (child.cpu.reg 12#5) = Crypto.Ed25519.FePow.foldedReference
        (fieldAt child.cpu (child.cpu.reg 10#5)) (fieldAt child.cpu (child.cpu.reg 11#5)) ∧
      ∀ p, ¬(scope (base + BitVec.ofNat 64 powOffset) child.cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  have route := stageSailPath i text pc even rights
  rw [← entry] at route
  have args := stage_argument_effect base i s pc
  rw [← entry] at args
  have landing : child.cpu.pc = base + BitVec.ofNat 64 powOffset := by
    rw [args.pc, selected]
    rfl
  let area := scope (base + BitVec.ofNat 64 powOffset) child.cpu
  have initial : child.clipped.cpu = view area child.cpu := rfl
  have geometry : scope (base + BitVec.ofNat 64 powOffset) child.clipped.cpu = area := rfl
  obtain ⟨path, result⟩ := serial_run child.clipped 255 rfl
  obtain ⟨out, full, same, footprint⟩ := restore_trace (scope := area)
    (congrArg BorrowScope.protected geometry ▸ path) child.cpu initial
  have returns : out.pc = child.cpu.reg 1#5 := by
    simpa only [same, initial, view_pc, view_register] using result.returns
  have status : out.reg 10#5 = 0#64 := by
    simpa only [same, view_register] using result.status
  have stack : out.reg 2#5 = child.cpu.reg 2#5 := by
    simpa only [same, initial, view_register] using result.stack
  have output : out.reg 8#5 = child.cpu.reg 8#5 := by
    simpa only [same, initial, view_register] using result.saved ⟨1, by decide⟩
  have sign : out.reg 9#5 = child.cpu.reg 9#5 := by
    simpa only [same, initial, view_register] using result.saved ⟨2, by decide⟩
  have bytes : fieldAt out (child.cpu.reg 12#5) = Crypto.Ed25519.FePow.foldedReference
      (fieldAt child.cpu (child.cpu.reg 10#5)) (fieldAt child.cpu (child.cpu.reg 11#5)) := by
    simpa only [same, initial, view_register, field_view] using result.exactBytes
  exact ⟨out, _, route.append (widenTrace full inside),
    ⟨pc, ⟨_, selected.symm ▸ entry ▸ FieldTrace.pow child, rfl⟩⟩,
    totalStageCount (route_count i s) (Crypto.Ed25519.FePow.RISCV64.complete_count child.clipped 255 (by decide)), landing, returns.trans args.link, status,
    stack.trans args.stack, output.trans args.output, sign.trans args.sign, bytes,
    fun p away => (footprint p away).trans (congrArg (·.cells p) args.memory)⟩

end Crypto.Ed25519.PointDecode.RISCV64
