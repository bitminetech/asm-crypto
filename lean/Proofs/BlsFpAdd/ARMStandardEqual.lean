import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519FeMul.ARM64AmbientSchedule
import Proofs.BlsFpAdd.ARMStandardSerial
import Proofs.BlsFpAdd.EthLibAdapter
import Proofs.BlsFpAdd.ARMStandardTrace
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace Crypto.BlsFpAdd.ARM64.Standard

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpSub.ARM64 (Reads Writes inputs constants)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved decoded_register_frame)

open Crypto.Kzg.FrSub.ARM64 (trace_of_public_for)
open Crypto.Poly1305.ARM64 (routineImage)

def standardCode := fullCode
def program (base : Address) : Arm64.Program := routineImage Crypto.BlsFpAdd.StandardImage.arm64Instructions base

def mainBody : List Arm64.Instr := inputs ++ additions ++ locate ++ constants ++ reduce ++ select ++ stores.take 3

def returnTail : List Arm64.Instr := stores.drop 3

theorem public_trace {base : Address} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (program base) s standardCode eventsS outS)
    (walkT : Replay (program base) t standardCode eventsT outT)
    (same : PublicRegisters (publicArgsFor 16 false) s t) : eventsS = eventsT := by
  have shape : standardCode = entryMoves ++ (mainBody ++ returnTail) := by
    simp [standardCode, fullCode, code, mainBody, returnTail, stores, List.append_assoc]
  rw [shape] at walkS walkT
  obtain ⟨left1, left2, eqL, entryL, restL⟩ := Crypto.BlsFpSqrt.ARM64.split_replay entryMoves walkS
  obtain ⟨right1, right2, eqR, entryR, restR⟩ := Crypto.BlsFpSqrt.ARM64.split_replay entryMoves walkT
  have entryPublic : left1 = right1 ∧ PublicRegisters ([0, 1, 2, 17, 30] : List (BitVec 5))
      (runDecoded entryMoves s) (runDecoded entryMoves t) := by
    apply Crypto.AES128CTR.ARM64.replay_public_after_transfer entryL entryR same
    · decide +kernel
    · decide +kernel
    · decide +kernel
  obtain ⟨mainL, tailL, eL, bodyL, endL⟩ := Crypto.BlsFpSqrt.ARM64.split_replay mainBody restL
  obtain ⟨mainR, tailR, eR, bodyR, endR⟩ := Crypto.BlsFpSqrt.ARM64.split_replay mainBody restR
  have args : PublicRegisters (Crypto.BlsFpAdd.ARM64.StandardTrace.publicArgsFor 16 false)
      (runDecoded entryMoves s) (runDecoded entryMoves t) := by
    apply entryPublic.2.restrict
    simp [Crypto.BlsFpAdd.ARM64.StandardTrace.publicArgsFor, List.Subset]
  obtain ⟨bodyEq, bodyPublic⟩ := Crypto.BlsFpAdd.ARM64.StandardTrace.trace_with_public bodyL bodyR args (by decide +kernel)
  have tailEq := (Crypto.AES128CTR.ARM64.replay_public endL endR bodyPublic (by simp [returnTail, stores, Crypto.AES128CTR.ARM64.needsFlags]) (by decide +kernel)).1
  rw [eqL, eqR, eL, eR, entryPublic.1, bodyEq, tailEq]

def imageRegion (base : Address) : Region := ⟨base, 156⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x2
def leftAddr (s : Arm64.State) := s.readReg64 .x0
def rightAddr (s : Arm64.State) := s.readReg64 .x1
def fieldRegion (base : Address) : Region := ⟨base, 48⟩

def modulusRegion (base : Address) : Region :=
  ⟨base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset, 48⟩

def scopeAt (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (modulusRegion base).Contains p ∨
    (((fieldRegion (leftAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧
      ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p

structure Call (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  standardCode : (program base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : readWords cpu.mem (base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset) = modulusWords
  leftValid : (readWords cpu.mem (leftAddr cpu)).value < modulus
  rightValid : (readWords cpu.mem (rightAddr cpu)).value < modulus
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  resultLeftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  resultRightDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedRight : (rightAddr cpu).toNat % 8 = 0
  alignedConstants : (modulusRegion base).base.toNat % 8 = 0
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true


structure Invocation (base : Address) extends Call base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

private theorem nth_inside (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by
  have := i.isLt
  omega

private theorem Call.operands {base : Address} (c : Call base) :
    Operands (runDecoded entryMoves c.cpu) := by
  obtain ⟨r0, r1, r2, lr, mem, sp, live, pc⟩ := prefix_effect c.cpu
  have table : constantAddr (runDecoded entryMoves c.cpu) =
      base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset := by
    simp [constantAddr, pc, c.pc, Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mem, r1, leftAddr] using
      (fun i => caller_region_read _ _ c.leftExtent c.readLeft _ _ (nth_inside i))
  · simpa [mem, r2, rightAddr] using
      (fun i => caller_region_read _ _ c.rightExtent c.readRight _ _ (nth_inside i))
  · rw [mem, table]
    exact fun i => caller_region_read _ _ c.constantsExtent c.readConstants _ _ (nth_inside i)
  · simpa [mem, table] using c.constantsMatch
  · simpa [mem, r0, resultAddr] using
      (fun i => caller_region_write _ _ c.resultExtent c.writeResult _ _ (nth_inside i))
  · simpa [mem, r1, leftAddr] using c.leftValid
  · simpa [mem, r2, rightAddr] using c.rightValid

private theorem resultByteHeld {base : Address} (c : Call base) (i : Fin 6) (j : Fin 8) :
    (scopeAt base c.cpu).protected (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega)

def leftInput (s : Arm64.State) : Words := readWords s.mem (leftAddr s)
def rightInput (s : Arm64.State) : Words := readWords s.mem (rightAddr s)
def answer (s : Arm64.State) : Words := addResidues (leftInput s) (rightInput s)

structure Result {base : Address} (c : Call base) (out : Arm64.State) : Prop where
  exactWords : readWords out.mem (resultAddr c.cpu) = answer c.cpu
  fieldValue : (readWords out.mem (resultAddr c.cpu)).value =
    ethlibReference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (scopeAt base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem checked_code : checkStraightLine program 0 standardCode = true := by decide +kernel

private structure SerialResult {base : Address} (c : Call base) (serialState : Arm64.State) : Prop where
  memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)
  status : serialState.readReg64 .x0 = 0#64
  ret : serialState.pc = c.cpu.readReg64 .lr
  stack : serialState.sp = c.cpu.sp
  running : serialState.status = c.cpu.status
  fieldValue : (answer c.cpu).value = ethlibReference (leftInput c.cpu).bytes (rightInput c.cpu).bytes
  saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu serialState

private theorem serial_result {base : Address} (c : Call base) :
    SerialResult c (runDecoded fullCode c.cpu) := by
  obtain ⟨memory, ret, stack, running, status⟩ := entry_serial c.cpu c.operands
  exact ⟨memory, status, ret, stack, running, residues_ethlib _ _ c.leftValid c.rightValid,
    decoded_register_frame nativeSaved standardCode c.cpu (by decide +kernel)⟩

private theorem native_path {base : Address} (c : Call base) :
    ∃ events, Replay (program base) c.cpu standardCode events (runDecoded fullCode c.cpu) := by
  have entry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay checked_code entry c.standardCode ((serial_result c).running.trans c.live)

attribute [local irreducible] fullCode

private theorem result_word {base : Address} (c : Call base) {serialState out : Arm64.State}
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)) (i : Fin 6) :
    out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) = nthWord (answer c.cpu) i.val := by
  have agree : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
    read64_eq_of_cells _ (fun j => (cells _ (resultByteHeld c i j)).symm)
  rw [agree, memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]

private theorem result_words {base : Address} (c : Call base) {serialState out : Arm64.State}
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = writeWords c.cpu.mem (resultAddr c.cpu) (answer c.cpu)) :
    readWords out.mem (resultAddr c.cpu) = answer c.cpu := by
  have word := result_word c cells memory
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  have h4 := word 4
  have h5 := word 5
  generalize answer c.cpu = w at h0 h1 h2 h3 h4 h5 ⊢
  cases w
  simp [readWords, nthWord] at h0 h1 h2 h3 h4 h5 ⊢
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem transport_result {base : Address} (c : Call base) {serialState out : Arm64.State}
    (facts : SerialResult c serialState) (states : CPUProjection serialState = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialState.mem out.mem) : Result c out := by
  obtain ⟨memory, status, ret, stack, running, fieldValue, regsSaved⟩ := facts
  have output := result_words c cells memory
  refine ⟨output, by rw [output]; exact fieldValue, ?_, (congrArg Arm64.State.pc states).symm.trans ret,
    (congrArg Arm64.State.status states).symm.trans (running.trans c.live), ?_, ?_⟩
  · exact (by simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 .x0) states).symm.trans status)
  · refine ⟨?_, (congrArg Arm64.State.sp states).symm.trans stack,
      (congrArg Arm64.State.vregs states).symm.trans regsSaved.vectors,
      (congrArg Arm64.State.fpsr states).symm.trans regsSaved.fpsr,
      (congrArg Arm64.State.tpidrEl0 states).symm.trans regsSaved.threadPointer⟩
    funext i
    have agree (r : Arm64.Reg) : out.readReg64 r = serialState.readReg64 r := by
      simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) states).symm
    unfold nonvolatile
    exact (agree _).trans (regsSaved.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held outside
    exact (cells p held).symm.trans (by
      rw [memory, writeWords]
      apply writeWords_outside
      exact caller_outside_delta _ c.resultExtent p outside)

private theorem straight_line : standardCode.all Crypto.Poly1305.ARM64.localInstruction = true :=
  checkStraightLine_permitted checked_code

private theorem steps_bound {base : Address} {s serialState : Arm64.State}
    {events : List InstructionObservation}
    (path : Replay (program base) s standardCode events serialState) : events.length ≤ 39 := by
  rw [path.event_count]
  decide +kernel

private theorem schedule_from_replay {base : Address} (c : Invocation base) (env : c.Environment)
    {serialState : Arm64.State} {events : List InstructionObservation}
    (path : Replay (program base) c.cpu standardCode events serialState)
    (facts : SerialResult c.toCall serialState) :
    ∃ out, ScheduledExecution (program base) env 0 c.cpu events out ∧ Result c.toCall out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, scheduled, states, cells⟩ := path.scheduled straight_line env c.permissions 0 c.cpu rfl
    (fun _ _ => rfl)
  exact ⟨out, scheduled, transport_result c.toCall facts states cells,
    path.borrowed_accesses straight_line c.permissions⟩

private theorem scheduleCall {base : Address} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (program base) c.cpu standardCode events (runDecoded fullCode c.cpu) ∧
      ScheduledExecution (program base) env 0 c.cpu events out ∧
      events.length ≤ 39 ∧ Result c.toCall out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path c.toCall
  obtain ⟨out, scheduled, result, accesses⟩ := schedule_from_replay c env path (serial_result c.toCall)
  exact ⟨out, events, path, scheduled, steps_bound path, result, accesses⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result c := Result c.toCall
  stepBound := fun _ => 39
  scheduled := fun {base} c env events out => ScheduledExecution (program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution (program base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters (publicArgsFor 16 false) a.cpu b.cpu

namespace bls_fp_add_standard

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduleCall call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduleCall a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduleCall b envB
    have observed := public_trace runA runB same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal
end bls_fp_add_standard

namespace Ambient


open Crypto.BlsFp12Mul.ARM64 (view view_mem code_view view_scoped restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private noncomputable def clipped {base : Address} (c : Call base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine {
    cpu := view sc c.cpu,
    pc := c.pc,
    live := c.live,
    standardCode := ?_,
    codeExtent := c.codeExtent,
    constantsExtent := c.constantsExtent,
    constantsMatch := ?_,
    leftValid := ?_,
    rightValid := ?_,
    resultExtent := c.resultExtent,
    leftExtent := c.leftExtent,
    rightExtent := c.rightExtent,
    resultLeftDisjoint := c.resultLeftDisjoint,
    resultRightDisjoint := c.resultRightDisjoint,
    codeDisjoint := c.codeDisjoint,
    constantsDisjoint := c.constantsDisjoint,
    alignedResult := c.alignedResult,
    alignedLeft := c.alignedLeft,
    alignedRight := c.alignedRight,
    alignedConstants := c.alignedConstants,
    alignedStack := c.alignedStack,
    alignedReturn := c.alignedReturn,
    readLeft := ?_,
    readRight := ?_,
    readConstants := ?_,
    writeResult := ?_,
    permissions := ?_ }

  · rw [view_mem]
    apply code_view c.standardCode
    intro i hi
    exact .inl (.inl (caller_region_contains_offset _ c.codeExtent i
      (by simpa [program, routineImage, imageRegion] using hi)))
  · simpa only [view_mem, readWords, restricted_read64] using c.constantsMatch
  · simpa only [leftAddr, view_mem, readWords, restricted_read64] using c.leftValid
  · simpa only [rightAddr, view_mem, readWords, restricted_read64] using c.rightValid
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inl hp, fun hit => c.resultLeftDisjoint p ⟨hit, hp⟩⟩))) (c.readLeft p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inr hp, fun hit => c.resultRightDisjoint p ⟨hit, hp⟩⟩))) (c.readRight p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl hp))) (c.readConstants p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write hp (c.writeResult p hp)
  · rw [view_mem]
    exact view_scoped sc c.cpu.mem

def Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

private theorem scheduled {base : Address} (c : Call base) (env : Environment c) :
    ∃ out events, Replay (program base) c.cpu standardCode events (runDecoded fullCode c.cpu) ∧
      ScheduledExecution (program base) env 0 c.cpu events out ∧
      events.length ≤ 39 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path c
  let small := clipped c
  obtain ⟨smallEvents, smallPath⟩ := native_path small.toCall
  have same : PublicRegisters (publicArgsFor 16 false) small.cpu c.cpu :=
    ⟨rfl, rfl, fun _ _ => rfl⟩
  have owned := smallPath.borrowed_accesses straight_line small.permissions
  rw [public_trace smallPath path same] at owned
  obtain ⟨out, native, cpus, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned
    path straight_line env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, path, native, steps_bound path,
    transport_result c (serial_result c) cpus cells, owned⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 39
  scheduled := fun {base} c env events out => ScheduledExecution (program base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution (program base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters (publicArgsFor 16 false) a.cpu b.cpu

namespace bls_fp_add_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, _, native, bound, result, owned⟩ := scheduled c env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ owned e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, pathA, nativeA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, pathB, nativeB, _, _, _⟩ := scheduled b envB
    rw [← public_trace pathA pathB same] at nativeB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_fp_add_standard

end Ambient
end Crypto.BlsFpAdd.ARM64.Standard
