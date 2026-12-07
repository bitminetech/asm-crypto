import Proofs.SHA512Block.ARM64FinalReplay
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.SHA512Block.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Reference.SHA512Block (Word)

def paddingLoopCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => paddingLoopCode n ++ (zeroTestCode ++ zeroByteCode)

theorem paddingLoopCode_local (n : Nat) : (paddingLoopCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have allowed : (zeroTestCode ++ zeroByteCode).all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [paddingLoopCode, ih, allowed]

private theorem paddingTest_public {image s t u v x y} (a : Replay image s zeroTestCode x u)
    (b : Replay image t zeroTestCode y v) (h : PublicRegisters [10#5, 21#5] s t) :
    x = y ∧ PublicRegisters [10#5, 21#5] u v :=
  replay_public a b h (by intro impossible; contradiction) (by decide +kernel)

private theorem paddingStore_public {image s t u v x y} (a : Replay image s zeroByteCode x u)
    (b : Replay image t zeroByteCode y v) (h : PublicRegisters [10#5, 21#5] s t) :
    x = y :=
  (replay_public a b h (by intro impossible; contradiction) (by decide +kernel)).1

set_option maxRecDepth 8192 in
theorem paddingLoop_tracePublic_at {bytes : List (Array UInt8)} {base : Word} {s t : Arm64.State}
    (check : checkStraightLine (routineImage bytes) 60 zeroTestCode = true)
    (write : checkStraightLine (routineImage bytes) 68 zeroByteCode = true)
    (pcS : s.pc = base + 60#64) (pcT : t.pc = base + 60#64)
    (textS : (routineImage bytes base).CodeLoaded s.mem) (textT : (routineImage bytes base).CodeLoaded t.mem)
    (awakeS : s.status = .Running) (awakeT : t.status = .Running)
    (firstS : s.readReg64 .x10 = 33#64) (firstT : t.readReg64 .x10 = 33#64)
    (writeS : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (writeT : ∀ i, 33 ≤ i → i < 128 → t.mem.canWrite (t.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (sp : s.sp = t.sp) (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    ∀ n ≤ 95, ∃ e, Replay (routineImage bytes base) s (paddingLoopCode n) e (seedZeroPrefix s n) ∧
      Replay (routineImage bytes base) t (paddingLoopCode n) e (seedZeroPrefix t n) := by
  intro n bound
  induction n with
  | zero => exact ⟨[], .nil _ awakeS, .nil _ awakeT⟩
  | succ n ih =>
    let i : Fin 129 := ⟨33 + n, by omega⟩
    let u := seedZeroPrefix s n
    let v := seedZeroPrefix t n
    have a := seedZeroPrefix_effect s firstS writeS n (by omega)
    have b := seedZeroPrefix_effect t firstT writeT n (by omega)
    have finalS := seedZeroPrefix_effect s firstS writeS (n + 1) bound
    have finalT := seedZeroPrefix_effect t firstT writeT (n + 1) bound
    have stepS := zeroTest_effect u i a.cursor
    have stepT := zeroTest_effect v i b.cursor
    obtain ⟨front, x, y⟩ := ih (by omega)
    have localS := x.keeps_code (paddingLoopCode_local n) textS
    have localT := y.keeps_code (paddingLoopCode_local n) textT
    obtain ⟨test, testS⟩ := fragment_replay check (a.pc.trans pcS) localS (stepS.status.trans (a.status.trans awakeS))
    obtain ⟨_, testT⟩ := fragment_replay check (b.pc.trans pcT) localT (stepT.status.trans (b.status.trans awakeT))
    have same : PublicRegisters [10#5, 21#5] u v := by
      refine ⟨a.pc.trans ((pcS.trans pcT.symm).trans b.pc.symm), a.stack.trans (sp.trans b.stack.symm), ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact a.cursor.trans b.cursor.symm
      · exact a.buffer.trans (buffer.trans b.buffer.symm)
    have after := paddingTest_public testS testT same
    have uPC : (runDecoded zeroTestCode u).pc = base + 68#64 := by
      rw [stepS.pc, if_neg (show i.val ≠ 128 by dsimp [i]; omega), a.pc, pcS, BitVec.add_assoc]
      rfl
    have vPC : (runDecoded zeroTestCode v).pc = base + 68#64 := by
      rw [stepT.pc, if_neg (show i.val ≠ 128 by dsimp [i]; omega), b.pc, pcT, BitVec.add_assoc]
      rfl
    obtain ⟨store, storeS⟩ := fragment_replay write uPC (testS.keeps_code (checkStraightLine_permitted check) localS)
      (finalS.status.trans awakeS)
    obtain ⟨_, storeT⟩ := fragment_replay write vPC (testT.keeps_code (checkStraightLine_permitted check) localT)
      (finalT.status.trans awakeT)
    have done := paddingStore_public storeS storeT after.2
    exact ⟨front ++ (test ++ store), x.append (testS.append storeS),
      y.append ((after.1.symm ▸ testT).append (done.symm ▸ storeT))⟩


theorem paddingLoop_tracePublic {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 60#64) (pcT : t.pc = base + 60#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (awakeS : s.status = .Running) (awakeT : t.status = .Running)
    (firstS : s.readReg64 .x10 = 33#64) (firstT : t.readReg64 .x10 = 33#64)
    (writeS : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (writeT : ∀ i, 33 ≤ i → i < 128 → t.mem.canWrite (t.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (sp : s.sp = t.sp) (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    ∀ n ≤ 95, ∃ e, Replay (seedFinalProgram base) s (paddingLoopCode n) e (seedZeroPrefix s n) ∧
      Replay (seedFinalProgram base) t (paddingLoopCode n) e (seedZeroPrefix t n) :=
  paddingLoop_tracePublic_at (bytes := Crypto.SHA512SeedImage.ARM64.final) (by decide +kernel) (by decide +kernel)
    pcS pcT textS textT awakeS awakeT firstS firstT writeS writeT sp buffer

end Crypto.SHA512Block.ARM64
