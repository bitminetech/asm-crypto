import Proofs.KzgCellChallenge.ARMReturn

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution replay_linked LinkedSchedule)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode savedRegister read64_eq_of_cells)
open Crypto.Kzg.Challenge.ARM64 (replay_observes)
open Crypto.Kzg.FrInverse.ARM64 (restore_effect)
open Crypto.Kzg.Challenge.ARM64 (keepPlatformRegister abi_platform linked_frame)
open Crypto.Kzg.Challenge.ARM64.Digest (result_control)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay routineImage checkStraightLine_permitted)

structure Result {image : Image} {base : Word} (c : Invocation image base) (out : State) : Prop where
  value : encode (readLimbs out.mem (c.cpu.readReg64 .x0)) = referenceBytes c.args.commitments c.args.entries
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem saved_index (i : Fin 13) (not18 : i.val ≠ 0) :
    ∃ j : Fin 12, savedRegister j.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by
  let n : Nat := if i.val = 11 then 0 else if i.val = 12 then 1 else i.val + 1
  have small : n < 12 := by
    unfold n
    split
    · decide
    split
    · decide
    have := i.isLt
    omega
  refine ⟨⟨n, small⟩, ?_⟩
  have below := i.isLt
  by_cases lr : i.val = 12
  · simp [n, lr, savedRegister, Arm64.Reg.lr]
  by_cases fp : i.val = 11
  · simp [n, fp, savedRegister, Arm64.Reg.x29]
  have positive : i.val + 1 ≠ 0 := by omega
  have above : i.val + 1 ≠ 1 := by omega
  have offset : 17 + (i.val + 1) = 18 + i.val := by omega
  simp only [n, fp, lr, if_false, savedRegister, positive, above, offset]

theorem preserved_platform {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed before : State} {head sha wrapper body : List InstructionObservation}
    {hash : HashPath c transcript hashed head sha} (run : BeforeReturn hash before wrapper body) :
    RegisterFrame keepPlatformRegister c.cpu (runDecoded (restoreCode 96#64) before) := by
  have prologue := hash.ready.platform.trans (call_entry_platform .hash image base transcript)
  have child := abi_platform _ _ hash.call.abi
  have call := call_entry_platform .digest image base hashed
  have digest := abi_platform _ _ (result_control run.digestRun).2.2
  have tail := decoded_register_frame keepPlatformRegister (restoreCode 96#64) before (by decide +kernel)
  exact ((((prologue.trans child).trans call).trans digest).trans tail)

theorem exit_checked (image : Image) :
    checkStraightLine (routineImage (chunks image)) 320 (restoreCode 96#64) = true := by
  cases image <;> decide +kernel

set_option maxRecDepth 12000 in
theorem finish_run {image : Image} {base : Word} {c : Invocation image base}
    {transcript hashed before : State} {head sha args digest : List InstructionObservation}
    {hash : HashPath c transcript hashed head sha} (run : BeforeReturn hash before args digest) :
    ∃ out, LinkedExecution (text image base) c.cpu
      ((((head ++ sha) ++ args) ++ digest) ++ decodedEvents (restoreCode 96#64) before) out ∧ Result c out := by
  let out := runDecoded (restoreCode 96#64) before
  obtain ⟨returned, stack, mem, live, words⟩ := restore_effect (restoration_ready run)
  have awake : out.status = .Running := live.trans run.live
  have visited := (hash.wrapper_and_sha.append run.wrapperPath).append run.calleePath
  have loaded := visited.keeps_code (c.load .wrapper)
  have code : (routineImage (chunks image) base).CodeLoaded before.mem := by
    rw [chunk_code]; exact loaded
  have checked := exit_checked image
  obtain ⟨trace, replay⟩ := fragment_replay checked run.returned code awake
  rw [chunk_code] at replay
  have tail := replay_linked (imageAt := text image base) (routine := Routine.wrapper)
    replay (checkStraightLine_permitted checked)
  have eventTrace := replay_observes replay
  rw [eventTrace] at tail
  have executed := visited.append tail
  have keep := preserved_platform run
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, stack, keep.vectors, keep.fpsr, keep.threadPointer⟩
    funext i
    unfold nonvolatile
    by_cases x18 : i.val = 0
    · change out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) = _
      rw [x18]
      exact keep.regs 18#5 (by decide)
    · obtain ⟨j, reg⟩ := saved_index i x18
      change out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
        c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
      rw [← reg]
      exact words j
  refine ⟨out, executed, ⟨?_, returned, awake, abi, ?_⟩⟩
  · change encode (readLimbs (runDecoded (restoreCode 96#64) before).mem (c.cpu.readReg64 .x0)) = _
    rw [mem]
    exact run.result
  · intro p _ outside
    exact linked_frame executed c.permissions p outside awake

theorem serial_run {image : Image} {base : Word} (c : Invocation image base) :
    ∃ out events, LinkedExecution (text image base) c.cpu events out ∧ Result c out := by
  obtain ⟨_, _, _, _, hash⟩ := run_hash_path c
  obtain ⟨_, _, _, run⟩ := wrapper_runs_digest hash
  obtain ⟨out, path, result⟩ := finish_run run
  exact ⟨out, _, path, result⟩

private theorem result_limbs {image : Image} {base : Word} {c : Invocation image base}
    {m n : Arm64.Memory} (cells : SameCellsOn c.scope.protected m n) :
    readLimbs m (c.cpu.readReg64 .x0) = readLimbs n (c.cpu.readReg64 .x0) := by
  let result : Region := ⟨c.cpu.readReg64 .x0, 32⟩
  have member : result ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by
    simp [result, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  have word (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 (result.base + BitVec.ofNat 64 off) =
      n.read64 (result.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply cells
    apply Or.inr
    refine ⟨result, member, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change off + j.val < 32; have := j.isLt; omega)
  have low := word 0 (by decide)
  change m.read64 (c.cpu.readReg64 .x0 + 0#64) = n.read64 (c.cpu.readReg64 .x0 + 0#64) at low
  rw [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, show m.read64 (c.cpu.readReg64 .x0 + 8#64) = _ from word 8 (by decide),
    show m.read64 (c.cpu.readReg64 .x0 + 16#64) = _ from word 16 (by decide),
    show m.read64 (c.cpu.readReg64 .x0 + 24#64) = _ from word 24 (by decide)]

theorem transport_result {image : Image} {base : Word} {c : Invocation image base}
    {serial actual : State} (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn c.scope.protected serial.mem actual.mem)
    (result : Result c serial) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  refine ⟨?_, (congrArg State.pc cpu).symm.trans result.returned,
    (congrArg State.status cpu).symm.trans result.live,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · rw [← result_limbs cells]
    exact result.value
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)

theorem scheduled_run {image : Image} {base : Word} (c : Invocation image base)
    (env : BorrowEnvironment c.scope (fun _ => True)) :
    ∃ out events, LinkedSchedule (text image base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess c.scope (observedAccessEvent e) := by
  obtain ⟨serial, events, path, result⟩ := serial_run c
  obtain ⟨out, scheduled, cpu, cells⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, scheduled, transport_result cpu cells result, path.borrowed_accesses c.permissions⟩

end Crypto.Kzg.CellChallenge.ARM64
