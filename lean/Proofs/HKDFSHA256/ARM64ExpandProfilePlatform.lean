import Proofs.HKDFSHA256.ARM64ExpandProfileFrame
import Proofs.HMACSHA256.ARM64FinishPlatform

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.HMACSHA256.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def safeReg : Arm64.Reg → Bool
  | .gpr n => n != 18#5
  | _ => true

private def safeAddress : Arm64.AddrMode → Bool
  | .Offset .. | .UnscaledOffset .. | .RegOffset .. => true
  | .PreIndex r _ | .PostIndex r _ => safeReg r

private def safeInstr : Arm64.Instr → Bool
  | .b .. | .bCond .. | .cbz .. | .bl .. | .ret .. => true
  | .addSubImm _ _ d .. | .addSubShift _ _ d .. | .logicalShift _ _ d .. |
      .logicalImm _ _ d .. | .dataProc3 _ _ d .. | .condSelect _ _ d .. | .moveWide _ _ d .. => safeReg d
  | .ldr _ _ _ d a => safeReg d && safeAddress a
  | .ldp _ _ d e a => safeReg d && safeReg e && safeAddress a
  | .str _ _ a | .stp _ _ _ a => safeAddress a
  | _ => false

private theorem safeWrite (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64)
    (h : safeReg r = true) : keyPlatform (s.writeReg64 r v) = keyPlatform s := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr n =>
    have different : 18#5 ≠ n := by
      simp only [safeReg, bne, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      exact Ne.symm h
    by_cases z : n = 31#5 <;>
      simp [keyPlatform, Arm64.State.writeReg64, Arm64.State.readReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, different, z]

private theorem safeWriteWidth (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg)
    (v : BitVec 64) (ok : safeReg r = true) :
    keyPlatform (s.writeReg w r v) = keyPlatform s := by
  cases w <;> exact safeWrite _ _ _ ok

private theorem safeAddressWrite (s t : Arm64.State) (a : Arm64.AddrMode) (allowed : safeAddress a = true) :
    keyPlatform (match (Arm64.evalAddrMode s a).2 with
      | some (base, value) => t.writeReg64 base value
      | none => t) = keyPlatform t := by
  cases a <;> simp only [Arm64.evalAddrMode]
  all_goals first | rfl | exact safeWrite _ _ _ allowed

private theorem platformAdvance (s : Arm64.State) : keyPlatform s.advancePC = keyPlatform s := rfl

private theorem safeInstr_platform (i : Arm64.Instr) (s : Arm64.State) (allowed : safeInstr i = true) :
    keyPlatform (Arm64.execInstWithSvc Arm64.noSyscalls i s) = keyPlatform s := by
  cases i <;> simp only [safeInstr, Bool.false_eq_true, Bool.and_eq_true] at allowed
  all_goals simp only [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execAddSubShift,
    Arm64.execMoveWide, Arm64.execCondSelect, Arm64.execLogicalImm, Arm64.execLogicalShift, Arm64.execDataProc3,
    Arm64.execLdp, Arm64.execStp, Arm64.execLdr, Arm64.execStr]
  all_goals
    first
    | rfl
    | exact safeWrite _ _ _ (by rfl)
    | exact safeWriteWidth _ _ _ _ allowed
    | (split <;> first | rfl | exact safeWriteWidth _ _ _ _ allowed)
    | skip
  case cbz w nz r off => cases nz <;> simp <;> split <;> rfl
  case ldr w sz sign r mode =>
    split
    · rfl
    split
    · rfl
    exact (safeWriteWidth _ _ _ _ allowed.1).trans (safeAddressWrite _ _ _ allowed.2)
  case str sz r mode =>
    split
    · rfl
    split
    · rfl
    exact safeAddressWrite _ _ _ allowed
  case ldp w sign r q mode =>
    cases sign <;> cases w <;> simp only [Bool.false_eq_true, if_false, if_true]
    all_goals
      split
      · rfl
      split
      · rfl
      rw [platformAdvance]
      exact (safeWriteWidth _ _ _ _ allowed.1.2).trans
        ((safeWriteWidth _ _ _ _ allowed.1.1).trans (safeAddressWrite s s mode allowed.2))
  case stp w r q mode =>
    cases w <;> dsimp only []
    all_goals
      split
      · rfl
      split
      · rfl
      rw [platformAdvance]
      exact safeAddressWrite s _ mode allowed

private theorem expand_decoded_platform (j : Nat) (bound : j < 128)
    (i : Arm64.Instr) (s : Arm64.State) (decoded : decodeAt expand (4 * j) = some i) :
    keyPlatform (Arm64.execInstWithSvc Arm64.noSyscalls i s) = keyPlatform s := by
  have checked : ∀ k : Fin 128, ((decodeAt expand (4 * k.val)).map safeInstr).getD false = true := by
    decide +kernel
  have actual := checked ⟨j, bound⟩
  change ((decodeAt expand (4 * j)).map safeInstr).getD false = true at actual
  rw [decoded] at actual
  exact safeInstr_platform i s actual

theorem RoutineLocalSteps.expand_platform {base : Addr} {s out : Arm64.State} {trace}
    (run : RoutineLocalSteps (programAt expand base) s trace out)
    (loaded : (programAt expand base).CodeLoaded s.mem) :
    FinishPlatform s out := by
  induction run with
  | nil => exact FinishPlatform.refl _
  | @step i s out rest allowed live pos actual tail ih =>
    obtain ⟨off, fit, atPc⟩ := pos
    have size : (programAt expand base).code.length = 512 := by
      change expand.image.toList.length = 512
      decide +kernel
    have fit' : off + 4 ≤ 512 := size ▸ fit
    have pcAligned : s.pc.toNat % 4 = 0 := by
      unfold Arm64.Program.fetchMem at actual
      split at actual
      · contradiction
      split at actual
      · contradiction
      · omega
    obtain ⟨align, textFit, _⟩ := codeLoaded_iff.mp loaded
    change base.toNat + (programAt expand base).code.length ≤ 2 ^ 64 at textFit
    have offAlign : off % 4 = 0 := by
      have noWrap : base.toNat + off < 2 ^ 64 := by
        rw [size] at textFit
        omega
      have pcNat : s.pc.toNat = base.toNat + off := by
        change s.pc = base + _ at atPc
        rw [atPc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt noWrap]
      rw [pcNat, Nat.add_mod, show base.toNat % 4 = 0 from align, Nat.zero_add, Nat.mod_mod] at pcAligned
      exact pcAligned
    have offEq : off = 4 * (off / 4) := by omega
    have existsDecode : (decodeAt expand (4 * (off / 4))).isSome = true := by
      have finite : ∀ j : Fin 128, (decodeAt expand (4 * j.val)).isSome = true := by decide +kernel
      exact finite ⟨off / 4, by omega⟩
    cases decoded : decodeAt expand (4 * (off / 4)) with
    | none => simp [decoded] at existsDecode
    | some inst =>
      have fetched := fetch_at expand base s off inst loaded atPc (by omega) (by simpa only [← offEq] using decoded)
      have same := Option.some.inj (actual.symm.trans fetched)
      subst i
      have head : RoutineLocalSteps (programAt expand base) s
          [instructionObservation inst s] (Arm64.execInstWithSvc Arm64.noSyscalls inst s) :=
        .step allowed live ⟨off, fit, atPc⟩ actual (.nil _)
      exact (ih (head.keeps_code loaded)).trans (finish_exit_platform (expand_decoded_platform _ (by omega) _ _ decoded))

end Crypto.HKDFSHA256.ARM64
