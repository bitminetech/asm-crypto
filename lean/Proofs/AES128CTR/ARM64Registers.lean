import Proofs.ARM64.ImportedRound

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)

structure RegisterFrame (keep : Nat → Bool) (s out : Arm64.State) : Prop where
  regs : ∀ r : BitVec 5, keep r.toNat = true → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  vectors : out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  threadPointer : out.tpidrEl0 = s.tpidrEl0

theorem RegisterFrame.refl (keep : Nat → Bool) (s : Arm64.State) : RegisterFrame keep s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem RegisterFrame.trans {keep : Nat → Bool} {a b c : Arm64.State}
    (ab : RegisterFrame keep a b) (bc : RegisterFrame keep b c) : RegisterFrame keep a c :=
  ⟨fun r h => (bc.regs r h).trans (ab.regs r h), bc.vectors.trans ab.vectors,
    bc.fpsr.trans ab.fpsr, bc.threadPointer.trans ab.threadPointer⟩

private theorem RegisterFrame.pc {keep : Nat → Bool} {a b : Arm64.State} (h : RegisterFrame keep a b)
    (p : BitVec 64) : RegisterFrame keep a (b.setPC p) :=
  ⟨h.regs, h.vectors, h.fpsr, h.threadPointer⟩

private theorem RegisterFrame.advance {keep : Nat → Bool} {a b : Arm64.State} (h : RegisterFrame keep a b) :
    RegisterFrame keep a b.advancePC := ⟨h.regs, h.vectors, h.fpsr, h.threadPointer⟩

private theorem RegisterFrame.flags {keep : Nat → Bool} {a b : Arm64.State} (h : RegisterFrame keep a b)
    (flags : Arm64.PState) : RegisterFrame keep a (b.setPState flags) :=
  ⟨h.regs, h.vectors, h.fpsr, h.threadPointer⟩

private def registerWriteSafe (keep : Nat → Bool) (r : Arm64.Reg) : Bool :=
  match r with
  | .gpr i => !keep i.toNat
  | _ => true

private def addressWriteSafe (keep : Nat → Bool) (mode : Arm64.AddrMode) : Bool :=
  match mode with
  | .PreIndex base _ | .PostIndex base _ => registerWriteSafe keep base
  | .Offset .. | .UnscaledOffset .. | .RegOffset .. => true

def preservesRegisters (keep : Nat → Bool) (instr : Arm64.Instr) : Bool :=
  match instr with
  | .addSubImm _ _ d .. | .addSubShift _ _ d .. | .addSubExt _ _ d .. | .addSubCarry _ _ d ..
  | .logicalImm _ _ d .. | .logicalShift _ _ d .. | .moveWide _ _ d ..
  | .dataProc1 _ _ d .. | .dataProc3 _ _ d .. | .bitfield _ _ d .. | .adr _ d _
  | .extr _ d .. | .condSelect _ _ d .. => registerWriteSafe keep d
  | .ldr _ _ _ d m => addressWriteSafe keep m && registerWriteSafe keep d
  | .ldp _ _ d e m => addressWriteSafe keep m && registerWriteSafe keep d && registerWriteSafe keep e
  | .str _ _ m | .stp _ _ _ m => addressWriteSafe keep m
  | .b .. | .bCond .. | .cbz .. | .ret .. => true
  | _ => false

private theorem write_register_frame (keep : Nat → Bool) (s : Arm64.State) (dst : Arm64.Reg) (v : BitVec 64)
    (safe : registerWriteSafe keep dst = true) : RegisterFrame keep s (s.writeReg64 dst v) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r held
  cases dst with
  | sp | xzr => rfl
  | gpr d =>
    have different : r ≠ d := by
      intro eq
      subst d
      simp [registerWriteSafe, held] at safe
    by_cases zero : r = 31#5
    · simp [Arm64.State.readReg64, zero]
    · by_cases reserved : d = 31#5 <;>
        simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
          zero, different, reserved]

private theorem write_sized_frame (keep : Nat → Bool) (s : Arm64.State) (width : Arm64.RegWidth)
    (dst : Arm64.Reg) (v : BitVec 64) (safe : registerWriteSafe keep dst = true) :
    RegisterFrame keep s (s.writeReg width dst v) := by
  cases width
  · exact write_register_frame _ _ _ _ safe
  · exact write_register_frame _ _ _ _ safe

private theorem store_writeback_frame (keep : Nat → Bool) (s : Arm64.State) (m : Arm64.Memory)
    (base : Arm64.Reg) (v : BitVec 64) (safe : registerWriteSafe keep base = true) :
    RegisterFrame keep s ((s.setMem m).writeReg64 base v).advancePC := by
  have stored : RegisterFrame keep s (s.setMem m) := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  exact (stored.trans (write_register_frame keep (s.setMem m) base v safe)).advance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4900000 in
theorem instruction_register_frame (keep : Nat → Bool) (s : Arm64.State) (instr : Arm64.Instr)
    (safe : preservesRegisters keep instr = true) :
    RegisterFrame keep s (Arm64.execInstWithSvc Arm64.noSyscalls instr s) := by
  cases instr <;> simp only [preservesRegisters, Bool.false_eq_true, Bool.and_eq_true] at safe
  all_goals try
    rename_i mode
    have addressMode : Arm64.AddrMode := mode
    clear addressMode
    cases mode <;> simp only [addressWriteSafe, true_and] at safe
  all_goals
    simp only [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execAddSubExt, Arm64.execAddSubCarry,
      Arm64.execLdr, Arm64.execLdp, Arm64.execStr, Arm64.execStp, Arm64.execMoveWide, Arm64.execLogicalImm,
      Arm64.execDataProc1, Arm64.execDataProc3, Arm64.execAddSubShift, Arm64.execLogicalShift, Arm64.execBitfield,
      Arm64.execCondSelect, Arm64.evalAddrMode]
  all_goals repeat' split
  all_goals first
    | exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    | exact (write_sized_frame _ _ _ _ _ safe).advance
    | exact ((write_sized_frame _ _ _ _ _ safe).flags _).advance
    | exact (write_register_frame _ _ _ _ safe).advance
    | exact ((write_sized_frame _ _ _ _ _ safe.1).trans (write_sized_frame _ _ _ _ _ safe.2)).advance
    | exact ((write_register_frame _ _ _ _ safe.1).trans (write_sized_frame _ _ _ _ _ safe.2)).advance
    | exact (((write_register_frame _ _ _ _ safe.1.1).trans (write_sized_frame _ _ _ _ _ safe.1.2)).trans
        (write_sized_frame _ _ _ _ _ safe.2)).advance
    | exact store_writeback_frame _ _ _ _ _ safe

theorem decoded_register_frame (keep : Nat → Bool) (code : List Arm64.Instr) (s : Arm64.State)
    (safe : code.all (preservesRegisters keep) = true) : RegisterFrame keep s (runDecoded code s) := by
  induction code generalizing s with
  | nil => exact RegisterFrame.refl keep s
  | cons instr code ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (instruction_register_frame keep s instr safe.1).trans (ih _ safe.2)

def nativeSaved (r : Nat) : Bool := decide (18 ≤ r ∧ r ≤ 30)

end Crypto.AES128CTR.ARM64
