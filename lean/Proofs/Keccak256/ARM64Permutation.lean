import Proofs.Keccak256.ARM64RoundBody
import Proofs.Keccak256.Sponge
import Proofs.Keccak256.ARM64Path
import Proofs.ARM64.ImportedArithmetic

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak

def finishRound : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x5 .x5 1#12 false, .bCond .NE 0xfffffffffffffb50#64]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem finishRound_decoded :
    [decodeAt 0x594, decodeAt 0x598] = finishRound.map some := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem round_length : (roundCode.map List.length).getD 0 = 299 := by decide +kernel

private theorem subs_one (x : Address) :
    (Arm64.AddWithCarry64 x 0xfffffffffffffffe#64 true).1 = x - 1#64 := by
  exact addWithCarry64_sub x 1#64

private theorem subs_one_zero (x : Address) :
    (Arm64.AddWithCarry64 x (~~~(1#64)) true).2.z = (x - 1#64 == 0#64) := by
  change ((Arm64.AddWithCarry64 x 0xfffffffffffffffe#64 true).1 == 0#64) = _
  rw [subs_one]

private theorem setPC_reg (cpu : Arm64.State) (pc : Address) (reg : Arm64.Reg) :
    (cpu.setPC pc).readReg64 reg = cpu.readReg64 reg := by cases cpu; cases reg <;> rfl

private theorem setPState_reg (cpu : Arm64.State) (flags : Arm64.PState) (reg : Arm64.Reg) :
    (cpu.setPState flags).readReg64 reg = cpu.readReg64 reg := by cases cpu; cases reg <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finish_round (cpu : Arm64.State) (base : Address) (remaining : Nat)
    (atBranch : cpu.pc = base + 0x594#64)
    (counter : cpu.readReg64 .x5 = BitVec.ofNat 64 (remaining + 1)) (limit : remaining < ROUNDS) :
    let out := runRoundCode finishRound cpu
    out.pc = base + (if remaining = 0 then 0x59c else 0xe8) ∧
    out.sp = cpu.sp ∧ out.status = cpu.status ∧ out.mem = cpu.mem ∧
    out.readReg64 .x5 = BitVec.ofNat 64 remaining ∧ out.readReg64 .x6 = cpu.readReg64 .x6 ∧
    ∀ i, savedRegister i →
      out.readReg64 (.gpr (BitVec.ofNat 5 i)) = cpu.readReg64 (.gpr (BitVec.ofNat 5 i)) := by
  let flags := (Arm64.AddWithCarry64 (cpu.readReg64 .x5) (~~~(1#64)) true).2
  let afterSub := ((cpu.writeReg64 .x5 (cpu.readReg64 .x5 - 1#64)).setPState flags).advancePC
  have arithmetic : Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUBS .x5 .x5 1#12 false)
      cpu = afterSub := by
    simp [afterSub, flags, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.writeReg, Arm64.State.readReg, subs_one]
  have dec : cpu.readReg64 .x5 - 1#64 = BitVec.ofNat 64 remaining := by
    rw [counter, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have flag : flags.z = decide (remaining = 0) := by
    dsimp only [flags]
    rw [subs_one_zero, dec]
    by_cases last : remaining = 0
    · subst remaining
      rfl
    · have nz : BitVec.ofNat 64 remaining ≠ 0#64 := by
        intro zero
        have position := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change remaining < 24 at limit; omega)] at position
        exact last position
      simp [last, nz]
  have subPC : afterSub.pc = base + 0x598#64 := by
    change cpu.pc + 4#64 = _
    rw [atBranch, BitVec.add_assoc]
    rfl
  have subCounter : afterSub.readReg64 .x5 = BitVec.ofNat 64 remaining := by
    simp [afterSub, setPState_reg, Arm64.Reg.x5, dec]
  have subTable : afterSub.readReg64 .x6 = cpu.readReg64 .x6 := by
    simp (config := { decide := true }) [afterSub, setPState_reg, Arm64.Reg.x5, Arm64.Reg.x6]
  have subSaved (i : Nat) (outside : savedRegister i) :
      afterSub.readReg64 (.gpr (BitVec.ofNat 5 i)) = cpu.readReg64 (.gpr (BitVec.ofNat 5 i)) := by
    have small : i < 31 := by unfold savedRegister at outside; omega
    have pos : (BitVec.ofNat 5 i).toNat = i := by simp [Nat.mod_eq_of_lt (by omega : i < 32)]
    have noFive : BitVec.ofNat 5 i ≠ 5#5 := by
      intro eq
      have atFive := congrArg BitVec.toNat eq
      rw [pos] at atFive
      change i = 5 at atFive
      unfold savedRegister at outside
      omega
    have noZeroReg : BitVec.ofNat 5 i ≠ 31#5 := by
      intro eq
      have atThirtyOne := congrArg BitVec.toNat eq
      rw [pos] at atThirtyOne
      change i = 31 at atThirtyOne
      omega
    simp [afterSub, Arm64.Reg.x5, noFive, noZeroReg]
  simp only [runRoundCode, finishRound, List.foldl_cons, List.foldl_nil, arithmetic]
  have branch :
      Arm64.execInstWithSvc Arm64.noSyscalls (.bCond .NE 0xfffffffffffffb50#64) afterSub =
        if remaining = 0 then afterSub.advancePC
        else afterSub.setPC (base + 0xe8#64) := by
    have endAddress : afterSub.pc + 0xfffffffffffffb50#64 = base + 0xe8#64 := by
      rw [subPC, BitVec.add_assoc]
      rfl
    have when : afterSub.pstate.z = flags.z := rfl
    by_cases last : remaining = 0 <;>
      simp [Arm64.execInstWithSvc, Arm64.ConditionHolds, when, flag, last, endAddress]
  rw [branch]
  by_cases last : remaining = 0
  · rw [if_pos last, if_pos last]
    refine ⟨?_, rfl, rfl, rfl, subCounter, subTable, ?_⟩
    simp [subPC, BitVec.add_assoc]
    exact fun i kept => (reg_advance ..).trans (subSaved i kept)
  · rw [if_neg last, if_neg last]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [setPC_reg, subCounter]
    · rw [setPC_reg, subTable]
    · intro i kept
      rw [setPC_reg, subSaved i kept]

def permutationCode (code : List Arm64.Instr) : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => (code ++ finishRound) ++ permutationCode code n

def lanes (cpu : Arm64.State) : State := ofLanes fun lane => readWord cpu.sp cpu (.stack lane)

structure PermutationEntry (base table : Address) (cpu : Arm64.State) (index remaining : Nat) : Prop where
  pc : cpu.pc = base + (if remaining = 0 then 0x59c else 0xe8)
  pointer : cpu.readReg64 .x6 = wordAddress table index
  counter : cpu.readReg64 .x5 = BitVec.ofNat 64 remaining
  access : RoundAccess cpu
  tableReadable : ∀ i : Fin ROUNDS, cpu.mem.canRead (wordAddress table i.val) 8 = true
  tableValue : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress table i.val) = RC[i].toBitVec
  tableOutside : ∀ (i : Fin ROUNDS) (k : Fin 8), OutsideFrameWords cpu.sp
    (wordAddress table i.val + BitVec.ofNat 64 k.val)

private theorem runRoundCode_append (a b : List Arm64.Instr) (cpu : Arm64.State) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem round_fragment : (roundCode.map (checkFragment 0xe8)).getD false = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem latch_fragment : checkFragment 0x594 finishRound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem run_permutation {base table : Address} {code : List Arm64.Instr}
    (identified : roundCode = some code) (remaining index : Nat) (cpu : Arm64.State)
    (bound : index + remaining ≤ ROUNDS) (entry : PermutationEntry base table cpu index remaining)
    (running : cpu.status = .Running) :
    let out := runRoundCode (permutationCode code remaining) cpu
    lanes out = roundLoop remaining index (lanes cpu) ∧
      PermutationEntry base table out (index + remaining) 0 ∧ out.sp = cpu.sp ∧ out.status = cpu.status ∧
      (∀ p, OutsideFrameWords cpu.sp p → out.mem.cells p = cpu.mem.cells p) ∧
      (∀ i, savedRegister i →
        out.readReg64 (.gpr (BitVec.ofNat 5 i)) = cpu.readReg64 (.gpr (BitVec.ofNat 5 i))) ∧
      AddressPath base cpu (permutationCode code remaining) := by
  induction remaining generalizing index cpu with
  | zero => simpa [permutationCode, runRoundCode, roundLoop] using
      (show lanes cpu = lanes cpu ∧ PermutationEntry base table cpu index 0 ∧ cpu.sp = cpu.sp ∧
          cpu.status = cpu.status ∧ (∀ p, OutsideFrameWords cpu.sp p → cpu.mem.cells p = cpu.mem.cells p) ∧
          (∀ i, savedRegister i → cpu.readReg64 (.gpr (BitVec.ofNat 5 i)) = cpu.readReg64 (.gpr (BitVec.ofNat 5 i))) ∧
          AddressPath base cpu []
        from ⟨rfl, entry, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, .nil cpu⟩)
  | succ remaining ih =>
    have valid : index < ROUNDS := by omega
    let i : Fin ROUNDS := ⟨index, valid⟩
    have tableAccess : TableAccess cpu RC[i] := by
      refine ⟨?_, ?_, ?_⟩
      · rw [entry.pointer]; exact entry.tableReadable i
      · rw [entry.pointer]; exact entry.tableValue i
      · rw [entry.pointer]; exact entry.tableOutside i
    obtain ⟨actual, exactBody, frame, count, pointer, preserves, computes⟩ := native_round cpu i entry.access tableAccess
    have same := Option.some.inj (exactBody.symm.trans identified)
    subst actual
    let mid := runRoundCode code cpu
    let next := runRoundCode finishRound mid
    have length := round_length
    rw [identified] at length
    change code.length = 299 at length
    have pc : mid.pc = base + 0x594#64 := by
      rw [show mid.pc = (runRoundCode code cpu).pc from rfl, frame.pc, entry.pc,
        if_neg (Nat.succ_ne_zero _), length, BitVec.add_assoc]
      rfl
    obtain ⟨stepPC, stepSP, stepStatus, memory, timer, tablePtr, stepRegs⟩ :=
      finish_round mid base remaining pc (count.trans entry.counter) (by omega)
    have sp : next.sp = cpu.sp := stepSP.trans frame.stack
    have status : next.status = cpu.status := stepStatus.trans frame.status
    have outside (p : Address) (far : OutsideFrameWords cpu.sp p) : next.mem.cells p = cpu.mem.cells p := by
      change (runRoundCode finishRound mid).mem.cells p = _
      rw [memory]
      exact frame.outside p far
    have cells (j : Fin ROUNDS) (k : Fin 8) : next.mem.cells (wordAddress table j.val + BitVec.ofNat 64 k.val) =
        cpu.mem.cells (wordAddress table j.val + BitVec.ofNat 64 k.val) :=
      outside _ (entry.tableOutside j k)
    have later : PermutationEntry base table next (index + 1) remaining := by
      refine ⟨stepPC, ?_, timer, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · change (runRoundCode finishRound mid).readReg64 .x6 = _
        rw [tablePtr, pointer, entry.pointer]
        simp [wordAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      · change (runRoundCode finishRound mid).spAligned = true
        simpa only [Arm64.State.spAligned, stepSP] using frame.access.aligned
      · intro n fit
        change (runRoundCode finishRound mid).mem.canRead (wordAddress (runRoundCode finishRound mid).sp n) 8 = true
        rw [stepSP, memory]
        exact frame.access.readable n fit
      · intro n fit
        change (runRoundCode finishRound mid).mem.canWrite (wordAddress (runRoundCode finishRound mid).sp n) 8 = true
        rw [stepSP, memory]
        exact frame.access.writable n fit
      · intro j
        rw [canRead_cells_eq next.mem cpu.mem _ _ (fun k fit => cells j ⟨k, fit⟩)]
        exact entry.tableReadable j
      · intro j
        rw [Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (cells j)]
        exact entry.tableValue j
      · intro j k
        rw [sp]
        exact entry.tableOutside j k
    obtain ⟨finished, ready, stack, statusFinal, unchanged, regs, future⟩ :=
      ih (index + 1) next (by omega) later (status.trans running)
    have validBody := round_fragment
    rw [identified] at validBody
    simp only [Option.map_some, Option.getD_some] at validBody
    have body : AddressPath base cpu code := fragment_path (checked_fragment validBody)
      (by simpa only [if_neg (Nat.succ_ne_zero _)] using entry.pc) (frame.status.trans running)
    have latch : AddressPath base mid finishRound := fragment_path (checked_fragment latch_fragment) pc
      (status.trans running)
    have path : AddressPath base cpu (permutationCode code (remaining + 1)) := by
      rw [permutationCode]
      refine (body.append latch).append ?_
      rw [runRoundCode_append]
      exact future
    simp only [permutationCode, runRoundCode_append]
    refine ⟨?_, ?_, stack.trans sp, statusFinal.trans status, ?_, ?_, path⟩
    · have laneStep : lanes next = round i (lanes cpu) := by
        unfold lanes
        rw [show (fun lane => readWord next.sp next (.stack lane)) =
          (fun lane => readWord cpu.sp mid (.stack lane)) from by
            funext lane
            simp only [readWord, sp, show next.mem = mid.mem from memory]]
        exact computes
      rw [finished, laneStep]
      simp [roundLoop, valid, i]
    · simpa only [Nat.add_assoc, Nat.add_comm 1 remaining] using ready
    · intro p far
      exact (unchanged p (by rwa [sp])).trans (outside p far)
    · intro j kept
      exact (regs j kept).trans ((stepRegs j kept).trans (preserves j kept))

end Crypto.Keccak256.ARM64
