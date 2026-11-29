import Proofs.Keccak256.ARM64Retirement
import Proofs.ARM64.ImportedABI
import Proofs.ARM64.ImportedTraceRelation

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported

private def writeback : Arm64.AddrMode → List Arm64.Reg
  | .PreIndex r _ | .PostIndex r _ => [r]
  | _ => []

def destinations : Arm64.Instr → List Arm64.Reg
  | .adr _ dst _ | .addSubImm _ _ dst _ _ _ | .logicalImm _ _ dst _ _ |
    .moveWide _ _ dst _ _ | .bitfield _ _ dst _ _ _ | .extr _ dst _ _ _ |
    .logicalShift _ _ dst _ _ _ _ | .addSubShift _ _ dst _ _ _ _ |
    .addSubExt _ _ dst _ _ _ _ | .dataProc1 _ _ dst _ => [dst]
  | .ldr _ _ _ dst addr => dst :: writeback addr
  | .ldp _ _ dst other addr => dst :: other :: writeback addr
  | .str _ _ addr | .stp _ _ _ addr => writeback addr
  | _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
set_option linter.unusedSimpArgs false in
theorem scalar_preserves_gpr (i : Arm64.Instr) (cpu : Arm64.State) (r : BitVec 5)
    (allowed : permittedInstruction i = true) (noWrite : .gpr r ∉ destinations i) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i cpu).readReg64 (.gpr r) = cpu.readReg64 (.gpr r) := by
  by_cases zero : r = 31#5
  · simp [zero, Arm64.State.readReg64]
  cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  all_goals try cases ‹Arm64.AddrMode›
  all_goals
    simp only [destinations, writeback, List.mem_cons, List.not_mem_nil, or_false, not_or] at noWrite
    simp only [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm, Arm64.execMoveWide,
      Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.execAddSubExt,
      Arm64.execDataProc1, Arm64.execLdr, Arm64.execStr, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode,
      trace_read_reg_set_pc, trace_read_reg_set_status, trace_read_reg_advance,
      trace_read_reg_set_mem, trace_read_reg_set_pstate, trace_read_optional_flags]
  all_goals repeat' split
  all_goals simp_all [trace_read_write_reg64, trace_read_write_reg]
  all_goals grind

@[simp] private theorem stable_set_flags (s : Arm64.State) (flags : Arm64.PState) :
    returnStable (s.setPState flags) = returnStable s := by cases s; rfl

@[simp] private theorem stable_set_memory (s : Arm64.State) (m : Arm64.Memory) :
    returnStable (s.setMem m) = returnStable s := by cases s; rfl

@[simp] private theorem stable_write64 (s : Arm64.State) (r : Arm64.Reg) (v : Address) :
    returnStable (s.writeReg64 r v) = returnStable s := by cases s; cases r <;> rfl

@[simp] private theorem stable_write (s : Arm64.State) (r : Arm64.Reg) (v : Address) (w : Arm64.Width) :
    returnStable (s.writeReg w r v) = returnStable s := by cases w <;> simp [Arm64.State.writeReg]

@[simp] private theorem stable_optional_flags (s : Arm64.State) (flags : Option Arm64.PState) :
    returnStable (match flags with | some ps => s.setPState ps | none => s) = returnStable s := by
  cases flags <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
set_option linter.unusedSimpArgs false in
theorem scalar_preserves_context (i : Arm64.Instr) (cpu : Arm64.State) (allowed : permittedInstruction i = true)
    (running : (Arm64.execInstWithSvc Arm64.noSyscalls i cpu).status = .Running) :
    returnStable (Arm64.execInstWithSvc Arm64.noSyscalls i cpu) = returnStable cpu := by
  cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  all_goals try cases ‹Arm64.AddrMode›
  all_goals
    simp only [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm, Arm64.execMoveWide,
      Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.execAddSubExt,
      Arm64.execDataProc1, Arm64.execLdr, Arm64.execStr, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode]
      at running ⊢
  all_goals repeat' split
  all_goals simp_all

def saveGPR (i : BitVec 5) : Bool := decide (18 ≤ i.toNat ∧ i.toNat < 31)

private def preservesSaved (i : Arm64.Instr) : Bool :=
  (destinations i).all fun dst => match dst with
  | .gpr reg => !saveGPR reg
  | _ => true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem saved_decode_check :
    (decoded.map (fun sites => sites.all (fun site => preservesSaved site.2))).getD false = true := by
  decide +kernel

private theorem saved_unwritten {off : Nat} {i : Arm64.Instr} (selected : decodeAt off = some i)
    (r : BitVec 5) (caller : saveGPR r = true) : .gpr r ∉ destinations i := by
  unfold decodeAt instructionAt at selected
  obtain ⟨sites, checked, search⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨site, found, result⟩ := Option.bind_eq_some_iff.mp search
  have known := saved_decode_check
  rw [checked] at known
  have save := List.all_eq_true.mp known site (List.mem_of_find?_eq_some found)
  have same := Option.some.inj result
  rw [same] at save
  intro written
  have blocked := List.all_eq_true.mp save (.gpr r) written
  change (!saveGPR r) = true at blocked
  simp [caller] at blocked

theorem AddressPath.keeps_gpr {base : Address} {cpu : Arm64.State} {code : List Arm64.Instr}
    (path : AddressPath base cpu code) (r : BitVec 5) (save : saveGPR r = true) :
    (runRoundCode code cpu).readReg64 (.gpr r) = cpu.readReg64 (.gpr r) := by
  induction path with
  | nil => rfl
  | @step s off instruction tail _ _ decoded permitted _ ih =>
    exact ih.trans (scalar_preserves_gpr instruction s r permitted (saved_unwritten decoded r save))

theorem Execution.keeps_context {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Execution base cpu code events out)
    (ordinary : code.all permittedInstruction = true) : returnStable out = returnStable cpu := by
  induction run with
  | nil => rfl
  | @step s result inst tail observations _ _ later ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ordinary
    exact (ih ordinary.2).trans (scalar_preserves_context inst s ordinary.1 later.running_after)

theorem native_call_abi {base : Address} {cpu out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (path : AddressPath base cpu code)
    (observed : Execution base cpu code events out) (stack : out.sp = cpu.sp) :
    ModeledCPUABI cpu out := by
  apply modeled_cpu_abi _ _ (observed.keeps_context path.permitted) _ stack
  funext i
  rw [← observed.run_code]
  apply path.keeps_gpr
  unfold saveGPR
  have limit := i.isLt
  rw [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Crypto.Keccak256.ARM64
