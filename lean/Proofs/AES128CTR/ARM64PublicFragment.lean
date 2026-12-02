import Proofs.ARM64.ImportedTraceRelation
import Proofs.AES128CTR.ARM64Linked
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted routineImage fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure PublicRegisters (known : List (BitVec 5)) (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  values : ∀ r ∈ known, s.readReg64 (.gpr r) = t.readReg64 (.gpr r)

theorem PublicRegisters.restrict {known selected : List (BitVec 5)} {s t : Arm64.State}
    (h : PublicRegisters known s t) (subset : selected ⊆ known) : PublicRegisters selected s t :=
  ⟨h.pc, h.stack, fun r member => h.values r (subset member)⟩

theorem CtrNativeRun.done_running {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (r : CtrNativeRun base s events t) : t.status = .Running := by
  induction r <;> assumption

theorem call_observation_public {s t : Arm64.State} (d : BitVec 64) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl d) s = instructionObservation (.bl d) t := by
  change (⟨s.pc, s.pc + d, s.sp, s.sp, []⟩ : InstructionObservation) = ⟨t.pc, t.pc + d, t.sp, t.sp, []⟩
  rw [pc, sp]

def publicRegister (known : List (BitVec 5)) : Arm64.Reg → Bool
  | .sp | .xzr => true
  | .gpr r => r == 31#5 || known.contains r

theorem PublicRegisters.agrees {known : List (BitVec 5)} {s t : Arm64.State}
    (h : PublicRegisters known s t) (r : Arm64.Reg) (checked : publicRegister known r = true) :
    s.readReg64 r = t.readReg64 r := by
  cases r with
  | sp => exact h.stack
  | xzr => rfl
  | gpr r =>
    by_cases zero : r = 31#5
    · simp [zero, Arm64.State.readReg64]
    · exact h.values r (List.contains_iff_mem.mp (by simpa [publicRegister, zero] using checked))

def needsFlags (ops : List Arm64.Instr) : Bool :=
  match ops with
  | .bCond .. :: _ => true
  | _ => false

def checkPublicTransfer (known outputs : List (BitVec 5)) (i : Arm64.Instr) (nextFlags : Bool) : Bool :=
  ordinaryObservationForm i &&
  (accessRegisters i).all (publicRegister known) &&
  (match i with
   | .cbz _ _ reg _ | .ret reg => publicRegister known reg
   | _ => true) &&
  outputs.all (fun r => ((resultSources i r).map (List.all · (publicRegister known))).getD false) &&
  (!nextFlags || ((flagSources i).map (List.all · (publicRegister known))).getD false)

def checkPublicStep (known : List (BitVec 5)) (i : Arm64.Instr) (nextFlags : Bool) : Bool :=
  checkPublicTransfer known known i nextFlags

def checkPublicFragment (known : List (BitVec 5)) : List Arm64.Instr → Bool
  | [] => true
  | i :: tail => checkPublicStep known i (needsFlags tail) && checkPublicFragment known tail

set_option maxRecDepth 8192 in
theorem public_transfer {known outputs : List (BitVec 5)} {s t : Arm64.State} {i : Arm64.Instr} {tail : List Arm64.Instr}
    (same : PublicRegisters known s t) (flags : needsFlags (i :: tail) = true → s.pstate = t.pstate)
    (checked : checkPublicTransfer known outputs i (needsFlags tail) = true)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters outputs (execute i s) (execute i t) ∧
      (needsFlags tail = true → (execute i s).pstate = (execute i t).pstate) := by
  simp only [checkPublicTransfer, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨form, addresses⟩, control⟩, regs⟩, nextFlags⟩ := checked
  have address : RegistersAgree (accessRegisters i) s t :=
    fun r used => same.agrees r (List.all_eq_true.mp addresses r used)
  have decision : ControlAgree i s t := by
    cases i <;> try trivial
    · exact flags rfl
    · exact same.agrees _ control
    · exact same.agrees _ control
  have observation := ordinary_observation_eq i s t form same.pc same.stack address decision liveS liveT
  refine ⟨observation, ⟨congrArg InstructionObservation.nextPC observation, congrArg InstructionObservation.nextSP observation, ?_⟩, ?_⟩
  · intro r member
    have inputs := List.all_eq_true.mp regs r member
    apply result_sources_sound i r s t same.pc
    cases h : resultSources i r with
    | none => simp [h] at inputs
    | some sources =>
      rw [ResultInputsAgree, h]
      exact fun q selected => same.agrees q (List.all_eq_true.mp (by simpa [h] using inputs) q selected)
  · intro needed
    simp only [needed, Bool.not_true, Bool.false_or] at nextFlags
    apply flag_sources_sound i s t
    cases h : flagSources i with
    | none => simp [h] at nextFlags
    | some sources =>
      rw [FlagInputsAgree, h]
      exact fun q selected => same.agrees q (List.all_eq_true.mp (by simpa [h] using nextFlags) q selected)

set_option maxRecDepth 8192 in
theorem replay_public {image : Arm64.Program} {known : List (BitVec 5)}
    {s t outS outT : Arm64.State} {ops : List Arm64.Instr} {left right : List InstructionObservation}
    (runS : Replay image s ops left outS) (runT : Replay image t ops right outT)
    (same : PublicRegisters known s t) (flags : needsFlags ops = true → s.pstate = t.pstate)
    (checked : checkPublicFragment known ops = true) :
    left = right ∧ PublicRegisters known outS outT := by
  induction runS generalizing t outT right with
  | nil => cases runT; exact ⟨rfl, same⟩
  | step _ _ _ rest ih =>
    cases runT with
    | step _ _ _ other =>
      simp only [checkPublicFragment, Bool.and_eq_true] at checked
      obtain ⟨obs, next, nextFlags⟩ := public_transfer same flags checked.1 rest.running other.running
      obtain ⟨trace, final⟩ := ih other next nextFlags checked.2
      exact ⟨congrArg₂ List.cons obs trace, final⟩

theorem replay_public_after_transfer {image : Arm64.Program} {known outputs : List (BitVec 5)}
    {s t outS outT : Arm64.State} {head : Arm64.Instr} {tail : List Arm64.Instr}
    {left right : List InstructionObservation}
    (runS : Replay image s (head :: tail) left outS) (runT : Replay image t (head :: tail) right outT)
    (same : PublicRegisters known s t) (noFlags : needsFlags (head :: tail) = false)
    (step : checkPublicTransfer known outputs head (needsFlags tail) = true)
    (rest : checkPublicFragment outputs tail = true) :
    left = right ∧ PublicRegisters outputs outS outT := by
  cases runS with
  | step _ _ _ leftRest =>
    cases runT with
    | step _ _ _ rightRest =>
      obtain ⟨head, ready, flags⟩ := public_transfer same
        (by intro needed; rw [noFlags] at needed; cases needed) step leftRest.running rightRest.running
      obtain ⟨tail, done⟩ := replay_public leftRest rightRest ready flags rest
      exact ⟨congrArg₂ List.cons head tail, done⟩

theorem replay_observed_fragment {base : BitVec 64} {routine : CtrRoutine} {s : Arm64.State} {off : Nat}
    {ops : List Arm64.Instr} (checked : checkStraightLine (routineImage routine.bytes) off ops = true)
    (pc : s.pc = routine.address base + BitVec.ofNat 64 off) (loaded : CtrCodeLoaded base s.mem)
    (live : (runDecoded ops s).status = .Running) :
    Replay (routine.program base) s ops (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc (loaded routine) live
  rw [← replay.decoded_events]
  exact replay

theorem native_observed_fragment {base : BitVec 64} {routine : CtrRoutine} {s : Arm64.State} {off : Nat}
    {ops : List Arm64.Instr} (checked : checkStraightLine (routineImage routine.bytes) off ops = true)
    (pc : s.pc = routine.address base + BitVec.ofNat 64 off) (loaded : CtrCodeLoaded base s.mem)
    (live : (runDecoded ops s).status = .Running) :
    CtrNativeRun base s (decodedEvents ops s) (runDecoded ops s) :=
  CtrNativeRun.of_replay (routine := routine) (replay_observed_fragment checked pc loaded live) (checkStraightLine_permitted checked)

def preparedCallEvents (setup : List Arm64.Instr) (d : BitVec 64) (s : Arm64.State) : List InstructionObservation :=
  decodedEvents setup s ++ [instructionObservation (.bl d) (runDecoded setup s)]

theorem prepared_call_public {setup : List Arm64.Instr} {s t : Arm64.State} (d : BitVec 64)
    (args : decodedEvents setup s = decodedEvents setup t)
    (pc : (runDecoded setup s).pc = (runDecoded setup t).pc)
    (sp : (runDecoded setup s).sp = (runDecoded setup t).sp) : preparedCallEvents setup d s = preparedCallEvents setup d t :=
  congrArg₂ List.append args (congrArg (fun event => [event]) (call_observation_public d pc sp))

theorem native_observed_call {base : BitVec 64} {caller callee : CtrRoutine} {s : Arm64.State}
    {start site : Nat} {setup : List Arm64.Instr} {d : BitVec 64}
    (checked : checkStraightLine (routineImage caller.bytes) start setup = true)
    (pc : s.pc = caller.address base + BitVec.ofNat 64 start)
    (atCall : (runDecoded setup s).pc = caller.address base + BitVec.ofNat 64 site)
    (loaded : CtrCodeLoaded base s.mem) (live : (runDecoded setup s).status = .Running)
    (bound : site < 2 ^ 64) (opcode : caller.decode site = some (.bl d))
    (relocation : BitVec.ofNat 64 caller.offset + (BitVec.ofNat 64 site + d) = BitVec.ofNat 64 callee.offset) :
    let out := runDecoded (setup ++ [.bl d]) s
    CtrNativeRun base s (preparedCallEvents setup d s) out ∧ out.pc = callee.address base ∧
      out.readReg64 .lr = caller.address base + BitVec.ofNat 64 (site + 4) := by
  have prepared := native_observed_fragment (routine := caller) checked pc loaded live
  obtain ⟨call, destination, link, _⟩ :=
    native_call (caller := caller) (callee := callee) atCall bound (prepared.keeps_code loaded) live opcode relocation
  simp only [Crypto.Poly1305.ARM64.run_append]
  exact ⟨prepared.append call, destination, link⟩

theorem observed_fragment_public {base : BitVec 64} {routine : CtrRoutine} {off : Nat}
    {known : List (BitVec 5)} {s t : Arm64.State} {ops : List Arm64.Instr}
    (bound : checkStraightLine (routineImage routine.bytes) off ops = true)
    (checked : checkPublicFragment known ops = true) (noFlags : needsFlags ops = false)
    (same : PublicRegisters known s t) (pc : s.pc = routine.address base + BitVec.ofNat 64 off)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (liveS : (runDecoded ops s).status = .Running) (liveT : (runDecoded ops t).status = .Running) :
    decodedEvents ops s = decodedEvents ops t ∧ PublicRegisters known (runDecoded ops s) (runDecoded ops t) :=
  replay_public (replay_observed_fragment bound pc codeS liveS)
    (replay_observed_fragment bound (same.pc.symm.trans pc) codeT liveT) same
    (by intro needed; rw [noFlags] at needed; cases needed) checked

end Crypto.AES128CTR.ARM64
