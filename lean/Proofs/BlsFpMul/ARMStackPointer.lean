import Proofs.BlsFpMul.ARMLoop

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported (runDecoded)

private def noStackWrite (instr : Arm64.Instr) : Bool :=
  match instr with
  | .addSubShift _ _ d .. | .addSubCarry _ _ d .. | .moveWide _ _ d ..
  | .dataProc3 _ _ d .. | .adr _ d _ | .condSelect _ _ d .. => decide (d ≠ .sp)
  | .ldr _ _ _ d (.Offset _ _) => decide (d ≠ .sp)
  | .ldp _ _ d e (.Offset _ _) => decide (d ≠ .sp) && decide (e ≠ .sp)
  | _ => false

private theorem write_stack (s : Arm64.State) (d : Arm64.Reg) (width : Arm64.RegWidth)
    (v : BitVec 64) (h : d ≠ .sp) : (s.writeReg width d v).sp = s.sp := by
  cases width <;> cases d <;> first | rfl | contradiction

private theorem instr_sp (instr : Arm64.Instr) (s : Arm64.State) (h : noStackWrite instr = true) :
    (Arm64.execInstWithSvc Arm64.noSyscalls instr s).sp = s.sp := by
  cases instr <;> simp only [noStackWrite, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  all_goals try
    rename_i mode
    cases mode <;> simp only [noStackWrite, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  all_goals
    simp only [Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.execMoveWide,
      Arm64.execDataProc3, Arm64.execCondSelect, Arm64.execLdr, Arm64.execLdp, Arm64.evalAddrMode]
  all_goals repeat' split
  all_goals first
    | rfl
    | exact write_stack _ _ _ _ h
    | exact write_stack _ _ .W64 _ h
    | exact (write_stack _ _ _ _ h.2).trans (write_stack _ _ _ _ h.1)
    | exact (write_stack _ _ .W64 _ h.2).trans (write_stack _ _ .W64 _ h.1)

private theorem decoded_sp (code : List Arm64.Instr) (s : Arm64.State) (h : code.all noStackWrite = true) :
    (runDecoded code s).sp = s.sp := by
  induction code generalizing s with
  | nil => rfl
  | cons instr code ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (ih _ h.2).trans (instr_sp instr s h.1)

private theorem round_no_stack (offset : BitVec 64) : (round offset).all noStackWrite = true := rfl

theorem rounds_sp (offsets : List (BitVec 64)) (s : Arm64.State) :
    (runDecoded (roundsCode offsets) s).sp = s.sp := by
  induction offsets generalizing s with
  | nil => rfl
  | cons offset rest ih =>
    rw [rounds_cons, ih]
    exact decoded_sp _ _ (round_no_stack offset)

end Crypto.BlsFpMul.ARM64
