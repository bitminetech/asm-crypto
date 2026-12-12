import Proofs.KzgBitReversal.ARM64Entry
import Proofs.KzgBitReversal.EthLib
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BorrowedState

namespace Crypto.KzgBitReversal.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.KzgCellIndices.ARM64 (replay_observations)

open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.KzgCellIndices.ARM64 (observations_append)

def codeRegion (base : Address) : Region := ⟨base, 104⟩

def inputRegion (pointer : Address) : Region := ⟨pointer, 8⟩

def scope (base : Address) (array : Region) (s : Arm64.State) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨
    (inputRegion (s.readReg64 .x1)).Contains p ∨ (inputRegion (s.readReg64 .x2)).Contains p
  exclusive := array.Contains

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  imageLoaded : (image base).CodeLoaded cpu.mem
  codeValid : (codeRegion base).Valid
  stackAligned : cpu.sp.toNat % 16 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  bits : Nat
  bitsPositive : 0 < bits
  bitsFit : bits < 64
  stride : Nat
  multiple : stride % 16 = 0
  inputValid : ∀ r ∈ [Arm64.Reg.x1, Arm64.Reg.x2], (inputRegion (cpu.readReg64 r)).Valid
  inputAligned : ∀ r ∈ [Arm64.Reg.x1, Arm64.Reg.x2], (cpu.readReg64 r).toNat % 8 = 0
  inputRead : ∀ r ∈ [Arm64.Reg.x1, Arm64.Reg.x2], ∀ p,
    (inputRegion (cpu.readReg64 r)).Contains p → cpu.mem.canRead p 1 = true
  lengthArg : cpu.mem.read64 (cpu.readReg64 .x1) = BitVec.ofNat 64 (2 ^ bits)
  sizeArg : cpu.mem.read64 (cpu.readReg64 .x2) = BitVec.ofNat 64 stride
  extent : (arena (cpu.readReg64 .x0) bits stride).Valid
  arrayAligned : stride ≠ 0 → (cpu.readReg64 .x0).toNat % 8 = 0
  arrayCode : (arena (cpu.readReg64 .x0) bits stride).Disjoint (codeRegion base)
  arrayInputs : ∀ r ∈ [Arm64.Reg.x1, Arm64.Reg.x2],
    (arena (cpu.readReg64 .x0) bits stride).Disjoint (inputRegion (cpu.readReg64 r))
  readable : ∀ p, (arena (cpu.readReg64 .x0) bits stride).Contains p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (arena (cpu.readReg64 .x0) bits stride).Contains p → cpu.mem.canWrite p 1 = true

abbrev Invocation.array {base : Address} (call : Invocation base) : Region :=
  arena (call.cpu.readReg64 .x0) call.bits call.stride

abbrev Invocation.borrow {base : Address} (call : Invocation base) :=
  scope base call.array call.cpu

abbrev Invocation.Environment {base : Address} (call : Invocation base) :=
  BorrowEnvironment call.borrow (fun _ => True)

theorem Invocation.extentFits {base : Address} (call : Invocation base) :
    2 ^ call.bits * call.stride ≤ 2 ^ 64 := by
  have h := call.extent
  change (call.cpu.readReg64 .x0).toNat + 2 ^ call.bits * call.stride ≤ 2 ^ 64 at h
  omega

theorem Invocation.grants {base : Address} (call : Invocation base) :
    arenaGrants (call.cpu.readReg64 .x0) call.bits call.stride call.cpu.mem := by
  intro i j inside
  let off := i.val * call.stride + 8 * j
  have fits : off + 8 ≤ call.array.bytes := by
    have next := Nat.mul_le_mul_right call.stride (show i.val + 1 ≤ 2 ^ call.bits from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at next
    change off + 8 ≤ 2 ^ call.bits * call.stride
    dsimp [off]
    omega
  exact ⟨caller_region_read _ _ call.extent call.readable _ _ fits,
    caller_region_write _ _ call.extent call.writable _ _ fits⟩

private theorem Invocation.inputGrant {base : Address} (call : Invocation base) (r : Arm64.Reg)
    (input : r ∈ [Arm64.Reg.x1, Arm64.Reg.x2]) :
    call.cpu.mem.canRead (call.cpu.readReg64 r) 8 = true := by
  have grant := caller_region_read _ _ (call.inputValid r input) (call.inputRead r input) 0 8 (by change 8 ≤ 8; omega)
  simpa [inputRegion] using grant

private noncomputable def Invocation.clipped {base : Address} (call : Invocation base) : Invocation base := by
  let sc := call.borrow
  refine { call with
    cpu := view sc call.cpu
    imageLoaded := ?_
    inputRead := ?_
    lengthArg := ?_
    sizeArg := ?_
    readable := ?_
    writable := ?_ }
  · apply code_view call.imageLoaded
    intro i hi
    have size : (image base).code.length = 104 := by change (image 0).code.length = 104; decide +kernel
    rw [size] at hi
    exact .inl (.inl (caller_region_contains_offset _ call.codeValid i hi))
  · intro r input p inside
    apply restrict_byte_read (sc := sc) _ (call.inputRead r input p inside)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at input
    exact .inl (input.elim (fun h => .inr (.inl (h ▸ inside))) (fun h => .inr (.inr (h ▸ inside))))
  · exact (restricted_read64 _ _ _).trans call.lengthArg
  · exact (restricted_read64 _ _ _).trans call.sizeArg
  · exact fun p h => restrict_byte_read (.inr h) (call.readable p h)
  · exact fun p h => restrict_byte_write h (call.writable p h)

structure Result {base : Address} (call : Invocation base) (out : Arm64.State) : Prop where
  result : Array.ofFn (entries (bits := call.bits) (stride := call.stride) (call.cpu.readReg64 .x0) out.mem.read8) =
    EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
      (Array.ofFn (entries (bits := call.bits) (stride := call.stride) (call.cpu.readReg64 .x0) call.cpu.mem.read8))
  status : out.readReg64 .x0 = 0
  returns : out.pc = call.cpu.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = call.cpu.sp
  registers : RegisterFrame nativeSaved call.cpu out
  permissions : ∀ p, call.borrow.protected p → out.mem.perm p = call.cpu.mem.perm p
  frame : ∀ p, call.borrow.protected p → ¬call.array.Contains p → out.mem.cells p = call.cpu.mem.cells p

structure TimingProfile where
  cost : Arm64.Instr → Arm64.State → Nat
  publicCost : InstructionObservation → Nat
  law : ∀ i s, allowedInstruction i = true → cost i s = publicCost (instructionObservation i s)

def instructionUnits : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List InstructionObservation) : Nat :=
  (events.map profile.publicCost).sum

inductive Costed (program : Arm64.Program) (profile : TimingProfile) {borrow : BorrowScope}
    (env : BorrowEnvironment borrow (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Nat → Prop where
  | nil (tick : Nat) (s : Arm64.State) : Costed program profile env tick s [] s 0
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr}
      {rest : List InstructionObservation} {cost : Nat}
      (allowed : allowedInstruction op = true)
      (running : (env.advance tick s).status = .Running)
      (fetch : program.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : Costed program profile env (tick + 1) (Crypto.ChaCha20.ARM64.execute op (env.advance tick s)) rest out cost) :
      Costed program profile env tick s (instructionObservation op (env.advance tick s) :: rest) out
        (profile.cost op (env.advance tick s) + cost)

theorem costed {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation}
    (run : ScheduledExecution program env tick s events out) (profile : TimingProfile) :
    Costed program profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law _ _ allowed]
    exact .step allowed running fetched global safe ih

theorem Costed.erase {program : Arm64.Program} {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation} {profile : TimingProfile} {cost : Nat}
    (run : Costed program profile env tick s events out cost) : ScheduledExecution program env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running fetched global safe _ ih => exact .step allowed running fetched global safe ih

def stepBound (bits stride : Nat) : Nat := 8 + 2 ^ bits * (12 + 6 * (stride / 16))

def physicalTrace {base : Address} (call : Invocation base) : List InstructionObservation :=
  inputTrace call.cpu.pc call.cpu.sp (call.cpu.readReg64 .x1) (call.cpu.readReg64 .x2) ++
  invocationTrace (call.cpu.pc + 8) call.cpu.sp (call.cpu.readReg64 .x0)
    (call.cpu.readReg64 .lr) call.bits call.stride

private theorem serial_replays {base : Address} (call : Invocation base) :
    ∃ (first body : List InstructionObservation) (serial : Arm64.State),
      Replay (image base) call.cpu prepareInputs first (entered call.cpu) ∧
      Replay (image base) (entered call.cpu) (invocationCode call.bits call.stride) body serial ∧
      SerialResult call.bits call.stride (entered call.cpu) serial ∧
      first ++ body = physicalTrace call := by
  have n := call.inputGrant .x1 (by simp)
  have stride := call.inputGrant .x2 (by simp)
  obtain ⟨first, enterPath⟩ := enter_replay call.cpu call.pc call.live call.imageLoaded n stride
  obtain ⟨state, order, bytes, link⟩ := enter_registers call.cpu
  have index : (entered call.cpu).pc = base + 8 := by rw [entered, call.pc]; rfl
  have live : (entered call.cpu).status = .Running := call.live
  have localGrants : arenaGrants ((entered call.cpu).readReg64 .x0) call.bits call.stride
      (entered call.cpu).mem := by rw [state]; exact call.grants
  obtain ⟨body, replay⟩ := invocation_replay call.bits call.stride (entered call.cpu) index
    call.imageLoaded live call.bitsPositive call.bitsFit call.multiple call.extentFits
    (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants
  have effect := serial_call call.bits call.stride (entered call.cpu)
    call.bitsPositive call.bitsFit call.multiple call.extentFits
    (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants
  refine ⟨first, body, _, enterPath, replay, effect, ?_⟩
  rw [replay_observations enterPath, enter_trace call.cpu n stride, replay_observations replay,
    invocation_observes call.bits call.stride (entered call.cpu) live call.bitsPositive call.bitsFit
      call.multiple call.extentFits (bytes.trans call.sizeArg) (order.trans call.lengthArg) localGrants,
    state, link]
  rfl

private theorem physical_permissions {program : Arm64.Program} {sc : BorrowScope}
    {env : BorrowEnvironment sc (fun _ => True)} {tick s out events}
    (run : ScheduledExecution program env tick s events out) :
    ∀ p, sc.protected p → out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out op tail allowed running fetched global safe rest ih =>
    intro p owner
    have eq := env.cells tick s trivial p owner
    exact (ih p owner).trans ((allowed_permissions op allowed _ p).trans
      (by simp [Arm64.Memory.perm, eq]))

private theorem decoded_outcome {prog start code events out} (run : Replay prog start code events out) :
    out = runDecoded code start := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

theorem run_call {base : Address} (call : Invocation base) (env : call.Environment) :
    ∃ out events, ScheduledExecution (image base) env 0 call.cpu events out ∧
      events.length ≤ stepBound call.bits call.stride ∧ Result call out ∧
      (∀ e ∈ events, CallAccess call.borrow (observedAccessEvent e)) ∧
      events = physicalTrace call := by
  let narrow := call.clipped
  obtain ⟨first, body, serial, enterPath, scan, effect, trace⟩ := serial_replays call
  obtain ⟨smallFirst, smallBody, _, smallPrefix, smallScan, _, smallTrace⟩ := serial_replays narrow
  obtain ⟨scanAllowed, scanFrame⟩ := invocation_allowed call.bits call.stride
  have prefixAllowed : prepareInputs.all allowedInstruction = true := by decide +kernel
  have prefixFrame : prepareInputs.all frameInstruction = true := by decide +kernel
  have allowed : (prepareInputs ++ invocationCode call.bits call.stride).all allowedInstruction = true := by
    simp [prefixAllowed, scanAllowed]
  have same : first ++ body = smallFirst ++ smallBody := trace.trans smallTrace.symm
  have ownership : ∀ e ∈ first ++ body, CallAccess call.borrow (observedAccessEvent e) := by
    rw [same]
    exact borrowed_accesses (smallPrefix.append smallScan) allowed (view_scoped _ _)
  obtain ⟨out, ran, cpu, memory⟩ := replay_scheduled (enterPath.append scan) allowed env ownership 0 call.cpu
    rfl (fun _ _ => rfl)
  have prepared := decoded_frame prepareInputs call.cpu prefixFrame
  rw [enter_effect call.cpu (call.inputGrant .x1 (by simp)) (call.inputGrant .x2 (by simp))] at prepared
  have abi := prepared.trans (decoded_frame (invocationCode call.bits call.stride) (entered call.cpu) scanFrame)
  have serialEq := decoded_outcome scan
  rw [← serialEq] at abi
  have outRead (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  obtain ⟨state, _, _, link⟩ := enter_registers call.cpu
  refine ⟨out, first ++ body, ran, ?_, ⟨?_, (outRead .x0).trans effect.status,
    (congrArg Arm64.State.pc cpu).symm.trans (effect.returns.trans link),
    (congrArg Arm64.State.status cpu).symm.trans (effect.live.trans call.live),
    (congrArg Arm64.State.sp cpu).symm.trans effect.stack,
    ⟨fun r held => (outRead _).trans (abi.regs r held),
      (congrArg Arm64.State.vregs cpu).symm.trans abi.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans abi.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩,
    physical_permissions ran, ?_⟩, ownership, trace⟩
  · rw [List.length_append, enterPath.event_count, scan.event_count]
    have bound := invocation_bound call.bits call.stride
    change 2 + _ ≤ _
    unfold stepBound
    omega
  · have projected : entries (bits := call.bits) (stride := call.stride) (call.cpu.readReg64 .x0)
        out.mem.read8 = entries (call.cpu.readReg64 .x0) serial.mem.read8 := by
      funext i j
      let a := address (call.cpu.readReg64 .x0) i j
      exact read8_of_cell a (memory a (.inr (address_in_arena call.extent i j))).symm
    have exactEffect := effect.result
    rw [state] at exactEffect
    rw [projected, exactEffect]
    exact reference_eq_ethlib _
  · intro p held outside
    exact (memory p held).symm.trans
      (replay_outside scan (invocation_sites call.bits call.stride) p
        (fun e seen write => outside ((ownership e (List.mem_append_right first seen)).2.1 p write)))

def specification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := InstructionObservation
  Call := fun base => Invocation base × BitVec 32
  Environment := fun c => c.1.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => call.1.borrow
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := fun c out => Result c.1 out.cpu ∧ out.fpcr = c.2
  stepBound call := stepBound call.1.bits call.1.stride
  scheduled := fun {base} call env events out =>
    FramedExecution (image base) env 0 ⟨call.1.cpu, call.2⟩ events out
  costed := fun {base} call env profile events out cost =>
    FramedExecution (image base) env 0 ⟨call.1.cpu, call.2⟩ events out ∧ cost = profile.traceCost events
  samePublic a b := a.1.cpu.sp = b.1.cpu.sp ∧ a.1.cpu.readReg64 .x0 = b.1.cpu.readReg64 .x0 ∧
    a.1.cpu.readReg64 .x1 = b.1.cpu.readReg64 .x1 ∧ a.1.cpu.readReg64 .x2 = b.1.cpu.readReg64 .x2 ∧
    a.1.cpu.readReg64 .lr = b.1.cpu.readReg64 .lr ∧ a.1.bits = b.1.bits ∧ a.1.stride = b.1.stride

namespace kzg_bit_reversal

def requirements : BorrowedState.Requirements :=
  ⟨specification, fun out => out.cpu.readReg64 .x0, fun _ => 0⟩

private theorem nativeEqual : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => instructionUnits) (fun run => run.1)
  · intro base call env
    obtain ⟨out, events, ran, bound, result, access, _⟩ := run_call call.1 env
    exact ⟨⟨out, call.2⟩, events, ran.withFPCR call.2, bound, ⟨result, rfl⟩, fun e hit a selected =>
      (List.mem_singleton.mp selected).symm ▸ access e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, _, _, _, traceA⟩ := run_call a.1 envA
    obtain ⟨outB, eventsB, runB, _, _, _, traceB⟩ := run_call b.1 envB
    obtain ⟨stack, state, n, stride, link, bits, size⟩ := same
    have traces : eventsA = eventsB := by
      rw [traceA, traceB, physicalTrace, physicalTrace, a.1.pc, b.1.pc, stack, state, n, stride, link, bits, size]
    rw [← traces] at runB
    exact ⟨⟨outA, a.2⟩, ⟨outB, b.2⟩, eventsA, profile.traceCost eventsA,
      ⟨runA.withFPCR a.2, rfl⟩, ⟨runB.withFPCR b.2, rfl⟩⟩

theorem equal : BorrowedState.Equal requirements := ⟨nativeEqual, fun _ _ result => result.1.status⟩

#print axioms equal

end kzg_bit_reversal
end Crypto.KzgBitReversal.ARM64
