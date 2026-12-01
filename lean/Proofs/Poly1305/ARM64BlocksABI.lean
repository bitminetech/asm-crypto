import Proofs.Poly1305.ARM64BlocksTrace
import Proofs.ARM64.ImportedABI

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

private structure PreservedRegisters (before after : Arm64.State) : Prop where
  nonvolatile : nonvolatile after = nonvolatile before
  vectors : after.vregs = before.vregs
  fpsr : after.fpsr = before.fpsr
  threadPointer : after.tpidrEl0 = before.tpidrEl0

private def scratch (r : Arm64.Reg) : Bool :=
  match r with
  | .gpr i => decide (i.toNat < 18)
  | _ => true

private def offsetAccess (m : Arm64.AddrMode) : Bool :=
  match m with
  | .Offset .. | .RegOffset .. => true
  | _ => false

private def abiSafe (i : Arm64.Instr) : Bool :=
  match i with
  | .addSubImm _ _ d .. | .addSubShift _ _ d .. | .addSubCarry _ _ d ..
  | .logicalImm _ _ d .. | .logicalShift _ _ d .. | .moveWide _ _ d ..
  | .dataProc3 _ _ d .. => scratch d
  | .ldr _ _ _ d m => offsetAccess m && scratch d
  | .ldp _ _ d e m => offsetAccess m && scratch d && scratch e
  | .str _ _ m | .stp _ _ _ m => offsetAccess m
  | .b .. | .bCond .. | .cbz .. | .ret .. => true
  | _ => false

private theorem abi_safe_program : blocksProgram.all abiSafe = true := by decide +kernel

private theorem keep_write (s : Arm64.State) (dst : Arm64.Reg) (v : Word) (safe : scratch dst = true) :
    PreservedRegisters s (s.writeReg64 dst v) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  funext j
  cases dst with
  | sp | xzr => rfl
  | gpr rd =>
    have hi := j.isLt
    have room : 18 + j.val < 2 ^ 5 := by omega
    have value : (BitVec.ofNat 5 (18 + j.val)).toNat = 18 + j.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt room]
    have different : BitVec.ofNat 5 (18 + j.val) ≠ rd := by
      intro eq
      have low : rd.toNat < 18 := of_decide_eq_true safe
      rw [eq] at value
      omega
    by_cases isZero : BitVec.ofNat 5 (18 + j.val) = 31#5
    · simp [nonvolatile, Arm64.State.readReg64, isZero]
    · by_cases reserved : rd = 31#5 <;>
        simp [nonvolatile, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
          Arm64.RegFile.write, isZero, different, reserved]

private theorem keep_write_sized (s : Arm64.State) (w : Arm64.RegWidth) (dst : Arm64.Reg) (v : Word)
    (safe : scratch dst = true) : PreservedRegisters s (s.writeReg w dst v) := by
  cases w
  · exact keep_write _ _ _ safe
  · exact keep_write _ _ _ safe

private theorem PreservedRegisters.trans {a b c : Arm64.State} (first : PreservedRegisters a b)
    (last : PreservedRegisters b c) : PreservedRegisters a c :=
  ⟨last.nonvolatile.trans first.nonvolatile, last.vectors.trans first.vectors,
    last.fpsr.trans first.fpsr, last.threadPointer.trans first.threadPointer⟩

private theorem PreservedRegisters.pc {a b : Arm64.State} (h : PreservedRegisters a b) (p : Word) :
    PreservedRegisters a (b.setPC p) := ⟨h.nonvolatile, h.vectors, h.fpsr, h.threadPointer⟩

private theorem PreservedRegisters.advance {a b : Arm64.State} (h : PreservedRegisters a b) :
    PreservedRegisters a b.advancePC := ⟨h.nonvolatile, h.vectors, h.fpsr, h.threadPointer⟩

private theorem PreservedRegisters.flags {a b : Arm64.State} (h : PreservedRegisters a b) (ps : Arm64.PState) :
    PreservedRegisters a (b.setPState ps) := ⟨h.nonvolatile, h.vectors, h.fpsr, h.threadPointer⟩

set_option maxHeartbeats 4400000 in
private theorem keep_simple (s : Arm64.State) (i : Arm64.Instr) (safe : abiSafe i = true) :
    PreservedRegisters s (execute i s) := by
  cases i <;> simp only [abiSafe, Bool.false_eq_true, Bool.and_eq_true] at safe
  all_goals try contradiction
  all_goals try
    rename_i mode
    have check : Arm64.AddrMode := mode
    clear check
    cases mode <;> simp only [offsetAccess, Bool.false_eq_true, Bool.true_eq, true_and, false_and, and_false] at safe
  all_goals try contradiction
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.execLdr,
      Arm64.execLdp, Arm64.execStr, Arm64.execStp, Arm64.execMoveWide, Arm64.execLogicalImm,
      Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execLogicalShift, Arm64.evalAddrMode]
  all_goals try dsimp only
  all_goals repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact (keep_write_sized _ _ _ _ safe).advance
    | exact ((keep_write_sized _ _ _ _ safe).flags _).advance
    | exact (keep_write _ _ _ safe).advance
    | exact ((keep_write_sized _ _ _ _ safe.1).trans (keep_write_sized _ _ _ _ safe.2)).advance
    | skip
  all_goals done

private theorem instruction_abi {s : Arm64.State} {i : Arm64.Instr} {j : Nat}
    (_bound : j < 55) (decoded : blocksProgram[j]? = some i) :
    PreservedRegisters s (execute i s) := by
  have member := List.mem_of_getElem? decoded
  exact keep_simple s i (List.all_eq_true.mp abi_safe_program i member)

private theorem replay_preserves_abi {base : Word} {s out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay (blocksImage base) s code events out) :
    PreservedRegisters s out := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step s out i _ _ _ declared _ _ ih =>
    obtain ⟨_, bound, _, decoded⟩ := declared_site declared
    have step := instruction_abi (s := s) bound decoded
    exact ⟨ih.nonvolatile.trans step.nonvolatile, ih.vectors.trans step.vectors,
      ih.fpsr.trans step.fpsr, ih.threadPointer.trans step.threadPointer⟩

theorem blocks_abi {base : Word} {s out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay (blocksImage base) s code events out)
    (stack : out.sp = s.sp) : ModeledCPUABI s out := by
  have frame := replay_preserves_abi run
  exact ⟨frame.nonvolatile, stack, frame.vectors, frame.fpsr, frame.threadPointer⟩

end Crypto.Poly1305.ARM64
