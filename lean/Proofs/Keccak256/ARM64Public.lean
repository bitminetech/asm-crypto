import Proofs.Keccak256.ARM64ABI
import Proofs.ARM64.ImportedTraceRelation

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported

def publicGPR (offset : Nat) (r : BitVec 5) : Bool :=
  let reg := r.toNat
  decide (reg = 0 ∨ reg = 1 ∨ reg = 30 ∨
    (reg = 2 ∧ 8 ≤ offset) ∨ (reg = 3 ∧ 12 ≤ offset) ∨ (reg = 4 ∧ 20 ≤ offset) ∨
    (reg = 5 ∧ 0xe8 ≤ offset ∧ offset < 0x59c) ∨
    (reg = 6 ∧ 0xe4 ≤ offset ∧ offset < 0x59c) ∨
    (reg = 8 ∧ 0x78 ≤ offset ∧ offset < 0xb0) ∨
    (reg = 9 ∧ ((0x7c ≤ offset ∧ offset < 0x94) ∨ (0xbc ≤ offset ∧ offset < 0xd8))))

def publicFlags (offset : Nat) : Bool := decide (offset = 0x4c ∨ offset = 0x80 ∨ offset = 0xd4 ∨ offset = 0x598)

def publicRegister (offset : Nat) : Arm64.Reg → Bool
  | .sp | .xzr => true
  | .gpr r => (r == 31#5) || publicGPR offset r

structure PublicAt (offset : Nat) (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  registers : ∀ r, publicGPR offset r = true → s.readReg64 (.gpr r) = t.readReg64 (.gpr r)
  flags : publicFlags offset = true → s.pstate = t.pstate

theorem PublicAt.read {offset : Nat} {s t : Arm64.State} (agree : PublicAt offset s t)
    (r : Arm64.Reg) (visible : publicRegister offset r = true) : s.readReg64 r = t.readReg64 r := by
  cases r with
  | sp => exact agree.stack
  | xzr => rfl
  | gpr i =>
    by_cases zero : i = 31#5
    · simp [Arm64.State.readReg64, zero]
    · exact agree.registers i (by simpa [publicRegister, zero] using visible)

def constantLoad : Arm64.Instr := .ldr .W64 .X64 false .x7 (.PostIndex .x6 8#64)

def keccakSources (inst : Arm64.Instr) (r : BitVec 5) : Option (List Arm64.Reg) :=
  if inst = constantLoad then
    if r = 7#5 then none else if r = 6#5 then some [.x6] else some [.gpr r]
  else resultSources inst r

def observationInputs (offset : Nat) (i : Arm64.Instr) : Bool :=
  (accessRegisters i).all (publicRegister offset) &&
    (match i with
      | .bCond .. => publicFlags offset
      | .cbz _ _ r _ | .ret r => publicRegister offset r
      | _ => true) &&
    (ordinaryObservationForm i || decide (i = constantLoad ∨ i =
       .addSubImm .W64 .SUB .sp .sp 400#12 false ∨ i = .addSubImm .W64 .ADD .sp .sp 400#12 false))

def transferInputs (before after : Nat) (i : Arm64.Instr) : Bool :=
  (List.range 31).all (fun index =>
    let r := BitVec.ofNat 5 index
    !publicGPR after r || ((keccakSources i r).map (List.all · (publicRegister before))).getD false) &&
    (!publicFlags after || ((flagSources i).map (List.all · (publicRegister before))).getD false)

def successors (offset : Nat) (i : Arm64.Instr) : List Nat :=
  let target (d : Address) := (BitVec.ofNat 64 offset + d).toNat
  match i with
  | .b d => [target d]
  | .bCond _ d | .cbz _ _ _ d => [offset + 4, target d]
  | .ret _ => []
  | _ => [offset + 4]

def publicSite (site : Nat × Arm64.Instr) : Bool :=
  let (off, inst) := site
  observationInputs off inst &&
    ((off < 12) || (successors off inst).all fun next =>
      decide (12 ≤ next ∧ next < 2^64) && transferInputs off next inst)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem public_instructions : (decoded.map (List.all · publicSite)).getD false = true := by
  decide +kernel

private theorem constant_effect (s : Arm64.State)
    (live : (Arm64.execInstWithSvc Arm64.noSyscalls constantLoad s).status = .Running) :
    Arm64.execInstWithSvc Arm64.noSyscalls constantLoad s =
      ((s.writeReg64 .x6 (s.readReg64 .x6 + 8#64)).writeReg64 .x7 (s.mem.read64 (s.readReg64 .x6))).advancePC := by
  have access : s.mem.canRead (s.readReg64 .x6) 8 = true := by
    by_contra denied
    change ¬s.mem.canRead (s.readReg64 (.gpr 6#5)) 8 = true at denied
    simp [constantLoad, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Reg.x6, denied] at live
  simp [constantLoad, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.Reg.x6, access]

theorem site_public_inputs {off : Nat} {inst : Arm64.Instr} (parsed : decodeAt off = some inst) :
    publicSite (off, inst) = true := by
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, known, remaining⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨site, found, actual⟩ := Option.bind_eq_some_iff.mp remaining
  have confirms : site = (off, inst) := Prod.ext (by simpa using List.find?_some found) (Option.some.inj actual)
  have checked := public_instructions
  rw [known] at checked
  have accepted := List.all_eq_true.mp checked site (List.mem_of_find?_eq_some found)
  simpa only [confirms] using accepted

set_option maxRecDepth 8192 in
theorem observation_public {off : Nat} {i : Arm64.Instr} {s t : Arm64.State}
    (visible : observationInputs off i = true) (related : PublicAt off s t)
    (sl : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running)
    (tl : (Arm64.execInstWithSvc Arm64.noSyscalls i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  simp only [observationInputs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at visible
  have addresses : RegistersAgree (accessRegisters i) s t :=
    fun r member => related.read r (List.all_eq_true.mp visible.1.1 r member)
  rcases visible.2 with ordinary | literal
  · have control : ControlAgree i s t := by
      cases i <;> try trivial
      · exact related.flags visible.1.2
      · exact related.read _ visible.1.2
      · exact related.read _ visible.1.2
    exact ordinary_observation_eq i s t ordinary related.pc related.stack addresses control sl tl
  · rcases literal with rfl | rfl | rfl
    · unfold instructionObservation
      rw [constant_effect s sl, constant_effect t tl]
      dsimp only
      have noStack (state : Arm64.State) :
          (((state.writeReg64 .x6 (state.readReg64 .x6 + 8#64)).writeReg64 .x7
            (state.mem.read64 (state.readReg64 .x6))).advancePC).sp = state.sp := by cases state; rfl
      rw [noStack, noStack]
      simp only [pc_advance, pc_write_reg64, related.pc, related.stack,
        dataAccesses_eq_of_registers constantLoad s t addresses]
    · exact sp_immediate_observation_eq .SUB 400#12 false s t related.pc related.stack
    · exact sp_immediate_observation_eq .ADD 400#12 false s t related.pc related.stack

private theorem result_public {before : Nat} {i : Arm64.Instr} {s t : Arm64.State}
    (related : PublicAt before s t) (r : BitVec 5)
    (accepted : ((keccakSources i r).map (List.all · (publicRegister before))).getD false = true)
    (sl : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running)
    (tl : (Arm64.execInstWithSvc Arm64.noSyscalls i t).status = .Running) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).readReg64 (.gpr r) =
      (Arm64.execInstWithSvc Arm64.noSyscalls i t).readReg64 (.gpr r) := by
  by_cases constant : i = constantLoad
  · subst i
    rw [constant_effect s sl, constant_effect t tl]
    by_cases zero : r = 31#5
    · simp [zero, Arm64.State.readReg64]
    by_cases data : r = 7#5
    · simp [keccakSources, data] at accepted
    by_cases pointer : r = 6#5
    · subst r
      have before : s.readReg64 .x6 = t.readReg64 .x6 :=
        related.read _ (by simpa [keccakSources] using accepted)
      simp only [trace_read_reg_advance, trace_read_write_reg64 _ _ _ _ zero,
        Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.gpr.injEq]
      simpa [Arm64.Reg.x6, before]
    · have same : s.readReg64 (.gpr r) = t.readReg64 (.gpr r) :=
        related.read _ (by simpa [keccakSources, data, pointer] using accepted)
      simp only [trace_read_reg_advance, trace_read_write_reg64 _ _ _ _ zero,
        Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.gpr.injEq, if_neg (Ne.symm pointer), if_neg (Ne.symm data), same]
  · apply result_sources_sound i r s t related.pc
    cases outcome : resultSources i r with
    | none => simp [keccakSources, constant, outcome] at accepted
    | some sources =>
      have included : sources.all (publicRegister before) = true := by simpa [keccakSources, constant, outcome] using accepted
      rw [ResultInputsAgree, outcome]
      exact fun source member => related.read source (List.all_eq_true.mp included source member)

theorem transfer_public {before after : Nat} {i : Arm64.Instr} {s t : Arm64.State}
    (accepted : transferInputs before after i = true) (initial : PublicAt before s t)
    (observed : instructionObservation i s = instructionObservation i t)
    (sl : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running)
    (tl : (Arm64.execInstWithSvc Arm64.noSyscalls i t).status = .Running) :
    PublicAt after (Arm64.execInstWithSvc Arm64.noSyscalls i s) (Arm64.execInstWithSvc Arm64.noSyscalls i t) := by
  simp only [transferInputs, Bool.and_eq_true] at accepted
  have pc := congrArg InstructionObservation.nextPC observed
  have stack := congrArg InstructionObservation.nextSP observed
  refine ⟨pc, stack, ?_, ?_⟩
  · intro r needed
    have nat := r.isLt
    have legal : r.toNat < 31 := by
      unfold publicGPR at needed
      simp only [decide_eq_true_eq] at needed
      omega
    have checked := List.all_eq_true.mp accepted.1 r.toNat (List.mem_range.mpr legal)
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, needed, Bool.not_true, Bool.false_or] at checked
    exact result_public initial r checked sl tl
  · intro needed
    have source := accepted.2
    simp only [needed, Bool.not_true, Bool.false_or] at source
    apply flag_sources_sound i s t
    cases found : flagSources i with
    | none => simp [found] at source
    | some regs =>
      simp only [found, Option.map_some, Option.getD_some] at source
      rw [FlagInputsAgree, found]
      intro reg inside
      exact initial.read reg (List.all_eq_true.mp source reg inside)

theorem step_target {base : Address} {i : Arm64.Instr} {s : Arm64.State} {off : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 off) (allowed : permittedInstruction i = true)
    (noReturn : isReturn i = false)
    (live : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) :
    ∃ dst ∈ successors off i, (Arm64.execInstWithSvc Arm64.noSyscalls i s).pc = base + BitVec.ofNat 64 dst := by
  have branch (d : Address) : s.pc + d = base + BitVec.ofNat 64 (BitVec.ofNat 64 off + d).toNat := by
    rw [pc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  have next : s.pc + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  case b d => exact ⟨_, by simp [successors], branch d⟩
  case bCond c d =>
    simp only [Arm64.execInstWithSvc]
    split
    · exact ⟨_, by simp [successors], branch d⟩
    · exact ⟨_, by simp [successors], next⟩
  case cbz w nonzero r d =>
    cases nonzero <;> simp only [Arm64.execInstWithSvc, Bool.false_eq_true, if_false, if_true]
    all_goals split
    all_goals first
      | exact ⟨_, by simp [successors], branch d⟩
      | exact ⟨_, by simp [successors], next⟩
  case ret r => simp [isReturn] at noReturn
  all_goals
    refine ⟨off + 4, by simp [successors], ?_⟩
    rw [sequential_pc _ rfl s live]
    exact next

/-- The observations of the completed call, one entry per retired instruction. -/
def trace : List Arm64.Instr → Arm64.State → List InstructionObservation
  | [], _ => []
  | i :: tail, cpu => instructionObservation i cpu ::
      trace tail (Arm64.execInstWithSvc Arm64.noSyscalls i cpu)

theorem Execution.observed_trace {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (execution : Execution base cpu code events out) :
    events = trace code cpu := by
  induction execution with
  | nil => rfl
  | step _ _ _ rest => simp only [trace, rest]

private theorem last_is_ret {code body : List Arm64.Instr}
    (shape : code = body ++ [.ret .lr]) (noReturn : body.all (fun i => !isReturn i) = true)
    {i : Arm64.Instr} {tail : List Arm64.Instr} (first : code = i :: tail) (future : tail ≠ []) :
    isReturn i = false ∧ ∃ rest, tail = rest ++ [.ret .lr] ∧ rest.all (fun i => !isReturn i) = true := by
  cases body with
  | nil =>
    rw [shape, List.nil_append] at first
    cases first
    exact (future rfl).elim
  | cons head rest =>
    rw [shape, List.cons_append] at first
    obtain ⟨headEq, tailEq⟩ := List.cons.inj first
    subst head
    simp only [List.all_cons, Bool.and_eq_true] at noReturn
    refine ⟨?_, rest, tailEq.symm, noReturn.2⟩
    cases h : isReturn i <;> simp_all

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem trace_public_after_header {base : Address} {s t : Arm64.State} {code body : List Arm64.Instr}
    {off : Nat} (related : PublicAt off s t) (start : s.pc = base + BitVec.ofNat 64 off)
    (point : 12 ≤ off) (fits : off < 2^64)
    (plan : AddressPath base s code) (shape : code = body ++ [.ret .lr])
    (noReturn : body.all (fun i => !isReturn i) = true)
    (sDone : (runRoundCode code s).status = .Running) (tDone : (runRoundCode code t).status = .Running) :
    trace code s = trace code t := by
  induction plan generalizing t off body with
  | nil => rfl
  | @step left offset instr tail pc bounded checked allowed following ih =>
    have same : offset = off := by
      have bits := (BitVec.add_right_inj _).mp (pc.symm.trans start)
      have natural := congrArg BitVec.toNat bits
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded, Nat.mod_eq_of_lt fits] using natural
    subst offset
    have site := site_public_inputs checked
    simp only [publicSite, Bool.and_eq_true, show ¬off < 12 by omega, decide_false, Bool.false_or] at site
    let a := Arm64.execInstWithSvc Arm64.noSyscalls instr left
    let b := Arm64.execInstWithSvc Arm64.noSyscalls instr t
    have aLive : a.status = .Running := run_running_before tail a following.permitted sDone
    have bLive : b.status = .Running := run_running_before tail b following.permitted tDone
    have obs := observation_public site.1 related aLive bLive
    simp only [trace, obs, List.cons.injEq, true_and]
    by_cases finished : tail = []
    · subst tail; rfl
    obtain ⟨notReturn, rest, endCode, noEarly⟩ := last_is_ret shape noReturn rfl finished
    obtain ⟨dst, successor, atDst⟩ := step_target start allowed notReturn aLive
    have transition := List.all_eq_true.mp site.2 dst successor
    simp only [Bool.and_eq_true, decide_eq_true_eq] at transition
    exact ih (transfer_public transition.2 related obs aLive bLive) atDst transition.1.1 transition.1.2
      endCode noEarly sDone tDone

end Crypto.Keccak256.ARM64
