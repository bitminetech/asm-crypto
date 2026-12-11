import Proofs.X25519Invert.ARM64LoopFrame

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

def platformReg : Arm64.Reg := .gpr 18

private theorem CallSite.platform (site : CallSite) (s : Arm64.State) :
    (productCall site s).readReg64 platformReg = s.readReg64 platformReg := by
  exact ((Crypto.X25519.Mul.Standard.ARM64.frame (site.callee s)).regs 18#5 (by decide)).trans
    ((site.enter_keeps _ (by decide : (18#5 : BitVec 5) ≠ 30#5)).trans ((site.prepare_frame s).regs 18#5 (by decide)))

private theorem table_platform (s : Arm64.State) :
    (runDecoded exponentTest s).readReg64 platformReg = s.readReg64 platformReg := by
  let ready := runDecoded beforeExponentBranch s
  have kept := decoded_register_frame nativeSaved beforeExponentBranch s (by decide +kernel)
  have held : ready.readReg64 platformReg = s.readReg64 platformReg := kept.regs 18#5 (by decide)
  change (execute skipProduct (execute variableShift ready)).readReg64 (.gpr 18#5) = _
  rw [skip_effect]
  split
  · rw [reg_advance, shift_effect, reg_advance]
    exact held
  · rw [reg_set_pc, shift_effect, reg_advance]
    exact held

private theorem round_platform (s : Arm64.State) (i : Fin 255) :
    (runRound s i).readReg64 platformReg = s.readReg64 platformReg := by
  have latch := decoded_register_frame (fun r => r == 18) advanceRound (afterProducts s i) (by decide +kernel)
  have keep : (runRound s i).readReg64 platformReg = (afterProducts s i).readReg64 platformReg :=
    latch.regs 18#5 (by decide)
  have square : (afterSquare s).readReg64 platformReg = s.readReg64 platformReg :=
    (table_platform _).trans (CallSite.square.platform s)
  rw [keep]
  unfold afterProducts
  split
  · rw [show execute (.b 20) (productCall .multiply (afterSquare s)) =
        (productCall .multiply (afterSquare s)).setPC
          ((productCall .multiply (afterSquare s)).pc + 20#64) from rfl, reg_set_pc]
    exact (CallSite.multiply.platform _).trans square
  · exact ((decoded_register_frame (fun r => r == 18) retainSquare (afterSquare s)
      (by decide +kernel)).regs 18#5 (by decide)).trans square

theorem loop_platform (s : Arm64.State) (n : Nat) (fits : n < 255) :
    (runLoop n fits s).readReg64 platformReg = s.readReg64 platformReg := by
  induction n generalizing s with
  | zero => exact round_platform s ⟨0, fits⟩
  | succ n ih => exact (ih _ (by omega)).trans (round_platform s ⟨n + 1, fits⟩)

theorem boundary_platform (s : Arm64.State) :
    (runDecoded finish (runLoop 254 (by decide) (runDecoded entry s))).readReg64 platformReg = s.readReg64 platformReg := by
  let head := runDecoded entry s
  let tail := runLoop 254 (by decide) head
  have entered := decoded_register_frame (fun r => r == 18) entry s (by decide +kernel)
  have returned := decoded_register_frame (fun r => r == 18) finish tail (by decide +kernel)
  exact (returned.regs 18#5 (by decide)).trans ((loop_platform head 254 (by decide)).trans (entered.regs 18#5 (by decide)))

end Crypto.X25519.Invert.ARM64
