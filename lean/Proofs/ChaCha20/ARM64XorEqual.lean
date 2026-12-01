import Proofs.ChaCha20.ARM64XorEntry

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Keccak256.ARM64 (destinations scalar_preserves_context scalar_preserves_gpr)

def XorInvocation.Environment {base : Address} (call : XorInvocation base) :=
  BorrowEnvironment (xorScope base call.cpu) (fun _ => True)

structure NativeXorResult {base : Address} (call : XorInvocation base) (out : Arm64.State) : Prop where
  output : Crypto.Reference.chacha20Xor
    (readBytes call.cpu.mem (xorKeyRegion call.cpu).base 32)
    (UInt32.ofBitVec (call.cpu.readReg32 .x2))
    (readBytes call.cpu.mem (xorNonceRegion call.cpu).base 12)
    (memoryBuffer call.cpu.mem (xorInputRegion call.cpu).base (xorInputRegion call.cpu).bytes) =
      .ok (memoryBuffer out.mem (xorOutputRegion call.cpu).base (xorOutputRegion call.cpu).bytes)
  returns : out.pc = call.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  outside : ∀ p, (xorScope base call.cpu).protected p →
    ¬(xorFrameRegion call.cpu).Contains p → ¬(xorOutputRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

private def keepsX18 (i : Arm64.Instr) : Bool :=
  (destinations i).all (fun r => decide (r ≠ .x18))

private theorem copy_keeps (w : CopyWidth) (n : Nat) : (copyPath w n).all keepsX18 = true := by
  have preserve : w.code.all keepsX18 = true := by cases w <;> decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [copyPath, List.replicate_succ, List.flatten_cons, List.all_append, preserve, Bool.true_and] using ih

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
private theorem body_keeps (s : Arm64.State) : (iterationPath s).all keepsX18 = true := by
  have h₁ : (blockArgs ++ [callBlock] ++ blockPath).all keepsX18 = true := by decide +kernel
  have h₂ : (nextSlice ++ initIndex).all keepsX18 = true := by decide +kernel
  have h₃ := copy_keeps (selectWidth s) (transferCount s)
  rw [iterationPath, List.all_append, List.all_append, List.all_append, h₁, h₃]
  simpa only [List.all_append, Bool.true_and, Bool.and_true] using h₂

private theorem chunks_keep (n : Nat) (s : Arm64.State) : (chunksPath n s).all keepsX18 = true := by
  have guard : inputGuard.all keepsX18 = true := by decide +kernel
  have back : backToInputGuard.all keepsX18 = true := by decide +kernel
  induction n generalizing s with
  | zero => exact guard
  | succ n ih =>
    rw [chunksPath]
    by_cases full : 64 ≤ remainingBytes s <;>
      simp [full, List.all_append, guard, back, body_keeps, ih]

private theorem xor_keeps (s : Arm64.State) : (xorPath s).all keepsX18 = true := by
  have entry : xorSetup.all keepsX18 = true := by decide +kernel
  have exit : xorExit.all keepsX18 = true := by decide +kernel
  simp [xorPath, List.all_append, entry, exit, chunks_keep]

private theorem Replay.xor_stable {base : Address} {s t : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (replay : Replay base s code events t)
    (allowed : code.all localInstruction = true) (x18 : code.all keepsX18 = true) :
    returnStable t = returnStable s ∧ t.readReg64 .x18 = s.readReg64 .x18 := by
  induction replay with
  | nil => exact ⟨rfl, rfl⟩
  | @step s t i rest obs _ _ next ih =>
    simp only [List.all_cons, Bool.and_eq_true, localInstruction, Bool.or_eq_true, decide_eq_true_eq] at allowed
    have ⟨context, platform⟩ := ih (by simpa [localInstruction] using allowed.2)
      (Bool.and_eq_true_iff.mp x18).2
    have noWrite : (.x18 : Arm64.Reg) ∉ destinations i := by
      intro member
      exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp x18).1 .x18 member) rfl
    rcases allowed.1 with ordinary | rfl
    · exact ⟨context.trans (scalar_preserves_context i s ordinary next.running),
        platform.trans (scalar_preserves_gpr i s 18#5 ordinary noWrite)⟩
    · exact ⟨context, platform⟩

private theorem modeled_nonvolatile {s t : Arm64.State} (result : XorResult s t)
    (platform : t.readReg64 .x18 = s.readReg64 .x18) : nonvolatile t = nonvolatile s := by
  have identity : ∀ i : Fin 13, i.val = 0 ∨ ∃ j : Fin 12,
    (.gpr (BitVec.ofNat 5 (18 + i.val)) : Arm64.Reg) = savedRegister j.val := by decide +kernel
  funext i
  rcases identity i with zero | ⟨j, yes⟩
  · have value : i = 0 := Fin.ext zero
    subst i
    exact platform
  · simpa only [nonvolatile, yes] using result.saved j

theorem xor_replay_abi {base : Address} {s t : Arm64.State} {events : List InstructionObservation}
    (replay : Replay base s (xorPath s) events t) (result : XorResult s t) : ModeledCPUABI s t := by
  obtain ⟨stable, platform⟩ := replay.xor_stable (xor_path_allowed s) (xor_keeps s)
  exact modeled_cpu_abi s t stable (modeled_nonvolatile result platform) result.stack

attribute [local irreducible] runDecoded runXor runChunks

private theorem native_xor_result {base : Address} (call : XorInvocation base) (serial out : Arm64.State)
    (result : XorResult call.cpu serial)
    (reference : Crypto.Reference.chacha20Xor (readBytes call.cpu.mem (xorKeyRegion call.cpu).base 32)
      (UInt32.ofBitVec (call.cpu.readReg32 .x2)) (readBytes call.cpu.mem (xorNonceRegion call.cpu).base 12)
      (memoryBuffer call.cpu.mem (xorInputRegion call.cpu).base (xorInputRegion call.cpu).bytes) =
      .ok (memoryBuffer serial.mem (xorOutputRegion call.cpu).base (xorOutputRegion call.cpu).bytes))
    (exterior : ∀ p, ¬(xorFrameRegion call.cpu).Contains p → ¬(xorOutputRegion call.cpu).Contains p →
      serial.mem.cells p = call.cpu.mem.cells p)
    (context : returnStable serial = returnStable call.cpu)
    (platform : serial.readReg64 .x18 = call.cpu.readReg64 .x18)
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (xorScope base call.cpu).protected serial.mem out.mem) :
    NativeXorResult call out := by
  have modeled := modeled_cpu_abi _ _ context (modeled_nonvolatile result platform) result.stack
  have sameReg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun c : Arm64.State => c.readReg64 r) cpu.symm
  have nonvol : nonvolatile out = nonvolatile serial := by
    funext i
    exact sameReg _
  have vregs : out.vregs = serial.vregs := by
    change (CPUProjection out).vregs = (CPUProjection serial).vregs
    exact congrArg Arm64.State.vregs cpu.symm
  have fpsr : out.fpsr = serial.fpsr := by
    change (CPUProjection out).fpsr = (CPUProjection serial).fpsr
    exact congrArg Arm64.State.fpsr cpu.symm
  have tp : out.tpidrEl0 = serial.tpidrEl0 := by
    change (CPUProjection out).tpidrEl0 = (CPUProjection serial).tpidrEl0
    exact congrArg Arm64.State.tpidrEl0 cpu.symm
  refine ⟨?_, (congrArg Arm64.State.pc cpu).symm.trans result.returns,
    (congrArg Arm64.State.status cpu).symm.trans result.status,
    ⟨nonvol.trans modeled.nonvolatile, (congrArg Arm64.State.sp cpu).symm.trans modeled.stack,
      vregs.trans modeled.vectors, fpsr.trans modeled.fpsr, tp.trans modeled.threadPointer⟩, ?_⟩
  · have output : readBytes serial.mem (xorOutputRegion call.cpu).base (xorOutputRegion call.cpu).bytes =
        readBytes out.mem (xorOutputRegion call.cpu).base (xorOutputRegion call.cpu).bytes := by
      apply Vector.ext
      intro i hi
      have inside := caller_region_contains_offset _ call.outputExtent i hi
      have unchanged := cells _ (.inr (.inr inside))
      simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, unchanged]
    simpa only [memoryBuffer, output] using reference
  · intro p protectedByte outsideFrame outsideOutput
    exact (cells p protectedByte).symm.trans (exterior p outsideFrame outsideOutput)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8200000 in
private theorem scheduled_xor {base : Address} (call : XorInvocation base) (env : call.Environment) :
    ∃ out obs, Replay base call.cpu (xorPath call.cpu) obs (runXor call.cpu) ∧
      ScheduledExecution base env 0 call.cpu obs out ∧
      obs.length ≤ 23 + 1512 * (((xorInputRegion call.cpu).bytes + 63) / 64) ∧
      NativeXorResult call out ∧ ∀ e ∈ obs, CallAccess (xorScope base call.cpu) (observedAccessEvent e) := by
  obtain ⟨obs, replay⟩ := xor_replay call.cpu call.entry call.pc call.code
  obtain ⟨key, nonce, source⟩ := call.inputs_away
  have result := xor_serial call.cpu call.entry
  have reference := xor_reference call.cpu call.entry key nonce source
  have info := setup_values call.cpu
  have size : remainingBytes (streamSetup call.cpu) = (xorInputRegion call.cpu).bytes :=
    congrArg BitVec.toNat info.2.2.2.2.2.2
  have target : targetBase (streamSetup call.cpu) = (xorOutputRegion call.cpu).base :=
    info.2.2.2.2.2.1
  have exterior (p : Address) (frame : ¬(xorFrameRegion call.cpu).Contains p)
      (out : ¬(xorOutputRegion call.cpu).Contains p) : (runXor call.cpu).mem.cells p = call.cpu.mem.cells p := by
    apply xor_exterior call.cpu call.entry _ (caller_outside_delta _ call.frameExtent p frame)
    rw [size, target]
    exact caller_outside_delta _ call.outputExtent p out
  generalize serialEq : runXor call.cpu = serial at result reference exterior replay ⊢
  have allowed := xor_path_allowed call.cpu
  obtain ⟨out, actual, cpu, cells⟩ := replay.scheduled allowed env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  obtain ⟨context, platform⟩ := replay.xor_stable allowed (xor_keeps call.cpu)
  refine ⟨out, obs, replay, actual, ?_,
    native_xor_result call serial out result reference exterior context platform cpu cells,
    replay.borrowed_accesses allowed call.permissions⟩
  rw [replay.event_count]
  have bound := xor_path_bound call.cpu
  rw [size] at bound
  exact bound

def xorSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := XorInvocation
  Environment := XorInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => xorScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := NativeXorResult
  stepBound := fun call => 23 + 1512 * (((xorInputRegion call.cpu).bytes + 63) / 64)
  scheduled := fun {base} call env events out => ScheduledExecution base env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution base env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := SameXorInputs a.cpu b.cpu

namespace chacha20_xor

def requirements : Stateless.Requirements := xorSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine xorSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_xor call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_xor a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_xor b envB
    have sameTrace := xor_public_trace a.entry b.entry same a.pc a.code b.code serialA serialB
    rw [← sameTrace] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost exec
    exact exec.1

end chacha20_xor
end Crypto.ChaCha20.ARM64
