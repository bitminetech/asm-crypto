import Proofs.Poly1305.ARM64Linked
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def platformRegister : Arm64.Reg := .gpr 18#5

private def outsidePlatform (r : Arm64.Reg) : Bool := decide (r ≠ platformRegister)

private def safeWriteback : Arm64.AddrMode → Bool
  | .PreIndex r _ | .PostIndex r _ => outsidePlatform r
  | _ => true

private def keepsPlatformScalar : Arm64.Instr → Bool
  | .addSubImm _ _ d .. | .addSubShift _ _ d .. | .addSubExt _ _ d .. | .addSubCarry _ _ d ..
  | .logicalImm _ _ d .. | .logicalShift _ _ d .. | .moveWide _ _ d .. | .dataProc3 _ _ d ..
  | .condSelect _ _ d .. | .bitfield _ _ d .. | .dataProc1 _ _ d .. | .extr _ d .. | .adr _ d .. => outsidePlatform d
  | .ldr _ _ _ d mode => outsidePlatform d && safeWriteback mode
  | .ldp _ _ d e mode => outsidePlatform d && outsidePlatform e && safeWriteback mode
  | .str _ _ mode | .stp _ _ _ mode => safeWriteback mode
  | .b .. | .bCond .. | .cbz .. | .ret .. | .bl .. => true
  | _ => false

def keepsPlatform (op : Arm64.Instr) : Bool :=
  match op with
  | .nop => true
  | _ => keepsPlatformScalar op

set_option maxRecDepth 32768 in
set_option maxHeartbeats 35000000 in
private theorem checked_routines (r : LinkedRoutine) :
    ∀ j : Fin ((r.program 0#64).code.length / 4), ((r.decode (4 * j.val)).map keepsPlatform).getD false = true := by
  cases r <;> decide +kernel

private theorem fetched_keeps_platform {base : Word} {r : LinkedRoutine} {s : Arm64.State} {op : Arm64.Instr}
    (site : (r.program base).fetch s.pc = some op) : keepsPlatform op = true := by
  let off := (s.pc - r.address base).toNat
  unfold Arm64.Program.fetch at site
  split at site
  · contradiction
  · change ((r.program base).readWordOff off).bind Arm64.decode = some op at site
    obtain ⟨word, existsWord, decoded⟩ := Option.bind_eq_some_iff.mp site
    have room : off % 4 = 0 ∧ off + 4 ≤ (r.program 0#64).code.length := by
      unfold Arm64.Program.readWordOff at existsWord
      split at existsWord
      · contradiction
      · rename_i aligned
        split at existsWord
        · rename_i a b c d rest shape
          have size := congrArg List.length shape
          change ((r.program 0#64).code.drop off).length = _ at size
          simp only [List.length_drop, List.length_cons] at size
          refine ⟨by simpa only [not_not] using aligned, by omega⟩
        · contradiction
    have position : 4 * (off / 4) = off := by omega
    have bound : off / 4 < (r.program 0#64).code.length / 4 := by omega
    have checked := checked_routines r ⟨off / 4, bound⟩
    change ((((r.program 0#64).readWordOff (4 * (off / 4))).bind Arm64.decode).map keepsPlatform).getD false = true at checked
    rw [position] at checked
    change ((((r.program base).readWordOff off).bind Arm64.decode).map keepsPlatform).getD false = true at checked
    rw [site] at checked
    exact checked

structure NativeABIFields (s t : Arm64.State) : Prop where
  platform : t.readReg64 platformRegister = s.readReg64 platformRegister
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tls : t.tpidrEl0 = s.tpidrEl0

private theorem NativeABIFields.trans {a b c : Arm64.State} (one : NativeABIFields a b)
    (two : NativeABIFields b c) : NativeABIFields a c :=
  ⟨two.platform.trans one.platform, two.vectors.trans one.vectors, two.fpsr.trans one.fpsr, two.tls.trans one.tls⟩

private theorem NativeABIFields.refl (s : Arm64.State) : NativeABIFields s s := ⟨rfl, rfl, rfl, rfl⟩

private theorem reg_field (s : Arm64.State) (r : Arm64.Reg) (v : Word) (notPlatform : outsidePlatform r = true) :
    NativeABIFields s (s.writeReg64 r v) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  have distinct := of_decide_eq_true notPlatform
  cases r with
  | sp | xzr => rfl
  | gpr j =>
    have different : 18#5 ≠ j := fun h => distinct (by rw [← h]; rfl)
    simp [platformRegister, reg_write_gpr, different]

private theorem sized_field (s : Arm64.State) (w : Arm64.RegWidth) (r : Arm64.Reg) (v : Word)
    (notPlatform : outsidePlatform r = true) : NativeABIFields s (s.writeReg w r v) := by
  cases w <;> exact reg_field _ _ _ notPlatform

private theorem NativeABIFields.advance {s t : Arm64.State} (one : NativeABIFields s t) :
    NativeABIFields s t.advancePC := ⟨one.platform, one.vectors, one.fpsr, one.tls⟩

private theorem NativeABIFields.flags {s t : Arm64.State} (one : NativeABIFields s t) (p : Arm64.PState) :
    NativeABIFields s (t.setPState p) := ⟨one.platform, one.vectors, one.fpsr, one.tls⟩

private theorem NativeABIFields.memory {s t : Arm64.State} (one : NativeABIFields s t) (m : Arm64.Memory) :
    NativeABIFields s (t.setMem m) := ⟨one.platform, one.vectors, one.fpsr, one.tls⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem keep_scalar_instruction (s : Arm64.State) (i : Arm64.Instr) (safe : keepsPlatformScalar i = true) :
    NativeABIFields s (execute i s) := by
  cases i <;> simp only [keepsPlatformScalar, Bool.false_eq_true, Bool.and_eq_true] at safe
  all_goals try contradiction
  all_goals try
    rename_i mode
    have addressMode : Arm64.AddrMode := mode
    clear addressMode
    cases mode <;> simp only [safeWriteback, Bool.true_eq, and_true] at safe
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execAddSubCarry,
      Arm64.execLdr, Arm64.execLdp, Arm64.execStr, Arm64.execStp, Arm64.execMoveWide, Arm64.execLogicalImm,
      Arm64.execDataProc3, Arm64.execDataProc1, Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execLogicalShift,
      Arm64.execBitfield, Arm64.execCondSelect, Arm64.evalAddrMode]
  all_goals try dsimp only
  all_goals repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact (reg_field _ _ _ (by decide : outsidePlatform .lr = true)).advance
    | exact ⟨(reg_field _ _ _ (by decide : outsidePlatform .lr = true)).platform, rfl, rfl, rfl⟩
    | exact (sized_field _ _ _ _ safe).advance
    | exact ((sized_field _ _ _ _ safe).flags _).advance
    | exact (reg_field _ _ _ safe).advance
    | exact ((reg_field _ _ _ safe).flags _).advance
    | exact ((sized_field _ _ _ _ safe.1).trans (sized_field _ _ _ _ safe.2)).advance
    | exact ((reg_field _ _ _ safe.2).trans (sized_field _ _ _ _ safe.1)).advance
    | exact (((reg_field _ _ _ safe.2).trans (sized_field _ _ _ _ safe.1.1)).trans
        (sized_field _ _ _ _ safe.1.2)).advance
    | exact (((NativeABIFields.refl _).memory _).trans (reg_field _ _ _ safe)).advance
    | skip
  all_goals done

private theorem keep_instruction (s : Arm64.State) (i : Arm64.Instr) (safe : keepsPlatform i = true) :
    NativeABIFields s (execute i s) := by
  by_cases isNop : i = .nop
  · subst i
    exact ⟨rfl, rfl, rfl, rfl⟩
  · apply keep_scalar_instruction
    cases i
    all_goals first | exact safe | exact (isNop rfl).elim

theorem LinkedExecution.abi_fields {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution base s events t) : NativeABIFields s t := by
  induction run with
  | nil => exact .refl _
  | @step s t op r events _ _ declared _ _ ih => exact (keep_instruction s op (fetched_keeps_platform declared)).trans ih

theorem modeled_abi_from_saved {s t : Arm64.State} (field : NativeABIFields s t) (stack : t.sp = s.sp)
    (restored : ∀ i : Fin 12, t.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val) =
      s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)) : ModeledCPUABI s t := by
  refine ⟨?_, stack, field.vectors, field.fpsr, field.tls⟩
  funext j
  by_cases platform : j.val = 0
  · have index : j = ⟨0, by decide⟩ := Fin.ext platform
    rw [index]
    exact field.platform
  have witness : ∀ j : Fin 13, j.val ≠ 0 → ∃ i : Fin 12,
      Crypto.HMACSHA256.ARM64.savedRegister i.val = .gpr (BitVec.ofNat 5 (18 + j.val)) := by decide +kernel
  obtain ⟨i, saved⟩ := witness j platform
  change t.readReg64 (.gpr _) = s.readReg64 (.gpr _)
  rw [← saved]
  exact restored i

end Crypto.Poly1305.ARM64
