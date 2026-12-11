import Proofs.Keccak256.RISCV64Memory
import Proofs.Keccak256.RISCV64Public
import Proofs.Keccak256.RISCV64Scheduling
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame
import Reference.Keccak256
import Proofs.Keccak256.RISCV64SailExecution
import Proofs.RISCV64.Generated.SailKeccak256InstructionsDecode
import Models.RISCV64SailWindow

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset memoryBytes32 read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions aligned_link within_scope)
open Crypto.Baseline
open Crypto.RISCV64.SailPort

def body : List Op := roundCode.getD []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
private theorem body_decoded : roundCode = some body := by
  have existsRound : roundCode.isSome = true := by decide +kernel
  cases known : roundCode with
  | none => simp [known] at existsRound
  | some code => simp only [body, known, Option.getD_some]

structure Invocation (base : Addr) where
  cpu : CPU
  message : Crypto.Reference.ByteList
  extent : Nat
  caller : MemoryEntry base cpu message extent (machineAuthority cpu.mem)
  executable : cpu.mem.canExec base (byteLength instructions + 2) = true
  machine : Machine
  board : ScalarBoard machine
  registersAndRAM : StateAgrees machine cpu
  imageWindow : RAMWindow base (byteLength instructions + 2)
  borrowWindow : ∀ p, (callMemory base cpu extent).scope.protected p → RAMWindow p 1

def Invocation.memory {base : Addr} (call : Invocation base) : CallMemory :=
  callMemory base call.cpu call.extent

def Invocation.view {base : Addr} (call : Invocation base) : CPU :=
  logicalState call.memory call.message call.cpu

private theorem codeBytes_eq : byteLength instructions = codeBytes := by
  set_option maxRecDepth 32768 in
  decide +kernel

private theorem Invocation.fetchable {base : Addr} (call : Invocation base) :
    call.cpu.mem.canExec base codeBytes = true := by
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
  intro j hj
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp call.executable
  rw [codeBytes_eq]
  omega

private theorem Invocation.readOnly {base : Addr} (call : Invocation base) :
    ImageReadOnly base call.cpu := by
  intro j hj
  have executable := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp call.executable j (by omega)
  simp [executable]

def Invocation.code {base : Addr} (call : Invocation base) : List Op :=
  callCode body call.message.bytes

def Invocation.bound {base : Addr} (call : Invocation base) : Nat :=
  2 * call.code.length

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = BitVec.ofNat 64 (Crypto.Reference.keccak256 call.message).1
  returns : out.pc = call.cpu.reg 1#5
  sp : out.reg 2#5 = call.cpu.reg 2#5
  abi : ∀ r ∈ savedRegisters, out.reg r = call.cpu.reg r
  digest : memoryBytes32 out.mem (call.cpu.reg 11#5) =
    (Crypto.Reference.keccak256 call.message).2.map UInt8.toBitVec
  preservesBorrowed : ∀ p, call.memory.scope.protected p →
    ¬call.memory.frame.Contains p → ¬call.memory.digest.Contains p → out.mem.cells p = call.cpu.mem.cells p
  permissions : ∀ p, call.memory.scope.protected p → out.mem.perm p = call.cpu.mem.perm p

structure Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule call.memory.scope.protected
  event : Nat → CPU → AccessEvent
  allowed : ∀ tick state, EnvironmentAccess call.memory.scope (event tick state)

def Invocation.Execution {base : Addr} (call : Invocation base) (environment : Environment call)
    (events : List Access) (out : CPU) : Prop :=
  ScheduledExecution base environment.schedule 0 call.cpu call.code events out ∧
    ∀ e ∈ events, AccessBound (call.memory.reads call.message) call.memory.scope.exclusive call.memory.image.Contains e

private theorem ScheduledExecution.permissions {base : Addr} {P : Addr → Prop}
    {schedule : MemorySchedule P} {tick start out code events}
    (run : ScheduledExecution base schedule tick start code events out) :
    ∀ p, P p → out.mem.perm p = start.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out op code events fetched grants tail ih =>
    intro p held
    have keeps := schedule.preserves tick s p held
    exact (ih p held).trans ((op.mem_perm (s.write (schedule.advance tick s)) p).trans
      (by
        change (schedule.advance tick s).perm p = s.mem.perm p
        simp only [Arm64.Memory.perm, keeps]))

structure TimingProfile where
  cost : Op → CPU → Nat
  observedCost : Access → Nat
  law : ∀ op cpu, cost op cpu = ((op.observations cpu).map observedCost).sum

def TimingProfile.traceCost (profile : TimingProfile) (events : List Access) : Nat :=
  (events.map profile.observedCost).sum

inductive CostedExecution (base : Addr) (profile : TimingProfile) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List Op → List Access → CPU → Nat → Prop where
  | nil (tick : Nat) (cpu : CPU) : CostedExecution base profile schedule tick cpu [] [] cpu 0
  | step {tick : Nat} {cpu out : CPU} {op : Op} {code : List Op} {events : List Access} {cost : Nat}
      (fetched : fetch base (cpu.write (schedule.advance tick cpu)) = some op)
      (grants : (op.observations (cpu.write (schedule.advance tick cpu))).all
        (allowed (cpu.write (schedule.advance tick cpu))) = true)
      (later : CostedExecution base profile schedule (tick + 1)
        (op.step (cpu.write (schedule.advance tick cpu))) code events out cost) :
      CostedExecution base profile schedule tick cpu (op :: code)
        (op.observations (cpu.write (schedule.advance tick cpu)) ++ events) out
        (profile.cost op (cpu.write (schedule.advance tick cpu)) + cost)

theorem ScheduledExecution.costed {base : Addr} {P : Addr → Prop} {schedule : MemorySchedule P}
    {tick : Nat} {s out : CPU} {code : List Op} {events : List Access} (path : ScheduledExecution base schedule tick s code events out)
    (profile : TimingProfile) : CostedExecution base profile schedule tick s code events out (profile.traceCost events) := by
  induction path with
  | nil => exact .nil _ _
  | step fetched grants _ ih =>
    simp only [TimingProfile.traceCost, List.map_append, List.sum_append, ← profile.law]
    exact .step fetched grants ih

theorem CostedExecution.erase {base : Addr} {P : Addr → Prop} {schedule : MemorySchedule P} {profile : TimingProfile}
    {tick s code events out cost} (path : CostedExecution base profile schedule tick s code events out cost) :
    ScheduledExecution base schedule tick s code events out := by
  induction path with
  | nil => exact .nil _ _
  | step fetched grants _ ih => exact .step fetched grants ih

private def accessUnits : TimingProfile :=
  ⟨fun op cpu => ((op.observations cpu).map fun _ => 1).sum, fun _ => 1, fun _ _ => rfl⟩

private theorem operand_count (op : Op) (cpu : CPU) : (op.observations cpu).length ≤ 2 := by
  rw [op.observes_fetch_and_data]
  cases op with
  | xorImmediate => simpa [Op.dataOperands]
  | core i =>
    cases i with
    | scalar i => rcases i with ⟨op, width⟩; cases op <;> simp [Op.dataOperands, Crypto.RISCV64.Op.accesses]
    | _ => simp [Op.dataOperands]

private theorem trace_bound (code : List Op) (cpu : CPU) : (observations code cpu).length ≤ 2 * code.length := by
  induction code generalizing cpu with
  | nil => simp [observations]
  | cons op rest ih =>
    have head := operand_count op cpu
    have tail := ih (op.step cpu)
    simp only [observations, List.length_append, List.length_cons]
    omega

theorem return_pc (code : List Op) (message : Crypto.Reference.ByteList) (cpu : CPU)
    (save : ∀ r ∈ savedRegisters, (runRoundCode (callCode code message.bytes) cpu).reg r = cpu.reg r)
    (even : (cpu.reg 1#5).toNat % 2 = 0) :
    (runRoundCode (callCode code message.bytes) cpu).pc = cpu.reg 1#5 := by
  let before := runRoundCode (initializationCode ++ fullBlocksCode code
    (message.bytes.size / EthLib.Cryptography.Hash.Keccak.RATE_256) ++
    finalBlockCode code (message.bytes.size % EthLib.Cryptography.Hash.Keccak.RATE_256)) cpu
  have result : runRoundCode (callCode code message.bytes) cpu = runRoundCode returnCode before :=
    runRoundCode_append ..
  have keep : (runRoundCode returnCode before).reg 1#5 = before.reg 1#5 := by
    apply runRoundCode_register
    have certificate : returnCode.all (fun i => decide (i.destination ≠ some 1#5)) = true := by decide +kernel
    intro i member
    exact of_decide_eq_true (List.all_eq_true.mp certificate i member)
  have link := save 1#5 (by decide)
  rw [result, keep] at link
  rw [result, (return_effect before).2.2.1, link]
  exact aligned_link _ even

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem call_under_schedule {base : Addr} (call : Invocation base) (env : Environment call) :
    ∃ actual events, call.Execution env events actual ∧ events.length ≤ call.bound ∧ Result call actual ∧
      (∀ e ∈ events, CallAccess call.memory.scope (memoryEvent e)) ∧
      events = observations call.code call.view := by
  have entry := original_call_entry call.caller
  obtain ⟨run, _, status, sp, regs, digest, outside⟩ :=
    native_call_from_permissions body_decoded call.cpu call.message entry call.caller.code
      call.readOnly (original_grants call.caller body_decoded call.fetchable)
  obtain ⟨image, protectedImage, _⟩ := logical_image call.caller
  have viewEntry := logical_call_entry call.caller
  obtain ⟨viewRun, _, _, _, _, _, _⟩ := native_call_from_permissions body_decoded call.view call.message
    viewEntry image protectedImage (logical_grants call.caller body_decoded)
  have scope : ScopedPermissions call.memory.scope call.view.mem :=
    ⟨fun _ h => call.caller.memory.read_protected (read_bound h),
      fun _ h => .inl (.inr (exec_bound h)), fun _ h => write_bound h⟩
  have same : SamePublicCall call.view call.cpu call.message call.message :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have trace : observations call.code call.view = observations call.code call.cpu :=
    call_public body_decoded call.view call.cpu call.message call.message viewEntry entry same
  have owned : ∀ e ∈ observations call.code call.cpu, CallAccess call.memory.scope (memoryEvent e) := by
    rw [← trace]
    exact viewRun.borrowed_accesses scope
  have imageHeld (i : Nat) (within : i < codeBytes) :
      call.memory.scope.protected (base + BitVec.ofNat 64 i) := by
    rw [← codeBytes_eq] at within
    have extent : byteLength instructions ≤ call.memory.image.bytes := by
      change byteLength instructions ≤ 0x620
      decide +kernel
    exact .inl (.inr (caller_region_contains_offset call.memory.image call.caller.memory.imageValid i
      (Nat.lt_of_lt_of_le within extent)))
  obtain ⟨out, actual, agreement⟩ :=
    run.scheduled env.schedule 0 (BorrowAgreement.refl _ _) (fun a h => within_scope (owned a h)) imageHeld
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = (runRoundCode call.code call.cpu).reg r := by
    unfold CPU.reg
    rw [← agreement.registers]
    rfl
  have returns := return_pc body call.message call.cpu regs call.caller.linkAligned
  have footprint : ∀ e ∈ observations call.code call.cpu,
      AccessBound (call.memory.reads call.message) call.memory.scope.exclusive call.memory.image.Contains e := by
    rw [← trace]
    exact viewRun.memory_safe (fun _ => read_bound) (fun _ => write_bound) (fun _ => exec_bound)
  refine ⟨out, observations call.code call.cpu, ⟨actual, footprint⟩, trace_bound _ _,
    ⟨(reg _).trans status, agreement.pc.symm.trans returns, (reg _).trans sp,
      fun r seen => (reg _).trans (regs r seen), ?_, ?_, actual.permissions⟩, owned, trace.symm⟩
  · change memoryBytes32 out.mem (call.cpu.reg 11#5) =
      (EthLib.Cryptography.Hash.Keccak.keccak256 call.message.bytes).map UInt8.toBitVec
    rw [← digest]
    apply Vector.ext
    intro i hi
    have inside := caller_region_contains_offset call.memory.digest call.caller.memory.digestValid i hi
    simp only [memoryBytes32, Vector.getElem_ofFn]
    exact read8_of_cell _ (agreement.memory _ (.inr (.inl inside))).symm
  · intro p held offFrame offDigest
    have dead := caller_outside_delta call.memory.frame call.caller.memory.frameValid p offFrame
    have untouched := caller_outside_delta call.memory.digest call.caller.memory.digestValid p offDigest
    exact (agreement.memory p held).symm.trans (outside p dead untouched)

def Invocation.SailExecution {base : Addr} (call : Invocation base) (environment : Environment call)
    (events : List Access) (out : CPU) : Prop :=
  ∃ final, SailSchedule base environment.schedule 0 call.machine call.cpu events final out ∧ StateAgrees final out ∧
    SystemRegistersAgree call.machine final

private theorem placed_execution {base : Addr} {call : Invocation base} {env : Environment call}
    {events : List Access} {out : CPU} (run : call.Execution env events out) :
    call.SailExecution env events out := by
  have extent : byteLength instructions + 2 ≤ call.memory.image.bytes := by
    change byteLength instructions + 2 ≤ 0x620
    decide +kernel
  have imageByte (j : Nat) (h : j < byteLength instructions + 2) :
      call.memory.image.Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset call.memory.image call.caller.memory.imageValid j (Nat.lt_of_lt_of_le h extent)
  have place : ChunkCodePlacement instructions base call.cpu.mem :=
    ⟨call.imageWindow, call.executable, keccak_chunks_packed⟩
  apply schedule_sail run.1 _ call.caller.code call.readOnly place
    (fun j h => Or.inl (Or.inr (imageByte j h))) _ call.board call.registersAndRAM
  · intro m profile n hn
    apply keccak256instructionsDecodeAtStarts m profile
    rw [← Option.some.inj keccak256instructionsDecodeStartsComplete]
    exact List.mem_range.mpr hn
  · intro a h kind
    have bounded := run.2 a h
    cases a with
    | fetch => cases kind
    | read address w =>
      exact RAMWindow.of_bytes (fun j hj => call.borrowWindow _ (call.caller.memory.read_protected (bounded j hj)))
    | write address w =>
      exact RAMWindow.of_bytes (fun j hj => call.borrowWindow _ (Or.inr (bounded j hj)))

def specification : BorrowedNative where
  State := CPU
  Event := Access
  Call := Invocation
  Environment := Environment
  Profile := fun _ => TimingProfile
  scope := fun call => call.memory.scope
  accesses e := [memoryEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.allowed tick state
  result := Result
  stepBound := Invocation.bound
  scheduled := fun call env events out => call.Execution env events out ∧ call.SailExecution env events out
  costed := fun {base} call env profile events out cost =>
    CostedExecution base profile env.schedule 0 call.cpu call.code events out cost ∧
      (∀ e ∈ events, AccessBound (call.memory.reads call.message) call.memory.scope.exclusive call.memory.image.Contains e) ∧
      call.SailExecution env events out
  samePublic a b := SamePublicCall a.cpu b.cpu a.message b.message

namespace keccak256

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => accessUnits) ?_
  · intro base call env
    obtain ⟨out, events, run, bound, result, permitted, _⟩ := call_under_schedule call env
    exact ⟨out, events, ⟨run,placed_execution run⟩, bound, result, fun e hit a seen => (List.mem_singleton.mp seen).symm ▸ permitted e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, obsA, runA, _, _, _, traceA⟩ := call_under_schedule a envA
    obtain ⟨outB, obsB, runB, _, _, _, traceB⟩ := call_under_schedule b envB
    change SamePublicCall a.cpu b.cpu a.message b.message at same
    have view : SamePublicCall a.view b.view a.message b.message :=
      ⟨same.stack, same.input, same.output, same.link, same.offset, same.count⟩
    have publicInputs := call_public body_decoded a.view b.view a.message b.message
      (logical_call_entry a.caller) (logical_call_entry b.caller) view
    have observations := traceA.trans (publicInputs.trans traceB.symm)
    rw [← observations] at runB
    exact ⟨outA, outB, obsA, profile.traceCost obsA, ⟨runA.1.costed profile, runA.2, placed_execution runA⟩, ⟨runB.1.costed profile, runB.2, placed_execution runB⟩⟩
  · intro base call env profile events out cost run
    exact ⟨⟨run.1.erase, run.2.1⟩,run.2.2⟩

end keccak256
end Crypto.Keccak256.RISCV64
