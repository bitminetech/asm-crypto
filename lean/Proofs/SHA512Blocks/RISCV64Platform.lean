import Proofs.SHA512Blocks.RISCV64Placement
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute execute_keeps_register)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (runBlock runBlocks_zero runBlocks_succ)
open Crypto.Ed25519.PublicKey.RISCV64 (inputBlock_exec schedule_exec groups_exec)

private def preservesPlatform (code : List Op) : Prop :=
  ∀ (s : CPU) (r : Reg), r = 3#5 ∨ r = 4#5 → (execute code s).reg r = s.reg r

private theorem preservesPlatform_of_targets (code : List Op)
    (gp : code.all (fun i => !(i.target == some 3#5)) = true)
    (tp : code.all (fun i => !(i.target == some 4#5)) = true) : preservesPlatform code := by
  intro s r h
  rcases h with rfl | rfl
  · exact execute_keeps_register code s _ gp
  · exact execute_keeps_register code s _ tp

set_option maxRecDepth 8192 in
private theorem core_registers (s : CPU) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    (blockCore s).reg r = s.reg r := by
  have parse := preservesPlatform_of_targets (inputBlockOps 16) (by decide +kernel) (by decide +kernel)
  have set := preservesPlatform_of_targets [scheduleStartCode] (by decide +kernel) (by decide +kernel)
  have schedule := preservesPlatform_of_targets (scheduleIterations 64) (by decide +kernel) (by decide +kernel)
  have setup := preservesPlatform_of_targets roundEntryCode (by decide +kernel) (by decide +kernel)
  have rounds := preservesPlatform_of_targets (iterateGroups 10) (by decide +kernel) (by decide +kernel)
  have feed := preservesPlatform_of_targets (feedWords 8) (by decide +kernel) (by decide +kernel)
  unfold blockCore blockRoundsDone blockRoundsStart blockScheduled blockScheduleStart blockParsed
  rw [← groups_exec, ← schedule_exec, ← inputBlock_exec]
  exact (feed _ _ h).trans ((rounds _ _ h).trans ((setup _ _ h).trans ((schedule _ _ h).trans
    ((set _ _ h).trans (parse _ _ h)))))

private theorem block_registers (s : CPU) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    (runBlock s).reg r = s.reg r := by
  let before := preservesPlatform_of_targets blockSetup (by decide +kernel) (by decide +kernel)
  let after := preservesPlatform_of_targets oneBlockTail (by decide +kernel) (by decide +kernel)
  exact (after _ _ h).trans ((core_registers _ _ h).trans (before _ _ h))

private theorem loop_registers (s : CPU) (r : Reg) (h : r = 3#5 ∨ r = 4#5) (n : Nat) :
    (Crypto.SHA512OneShot.RISCV64.runBlocks n s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rw [runBlocks_zero]
  | succ n ih => rw [runBlocks_succ, ih, block_registers _ _ h]

theorem returned_platformRegisters (s : CPU) (n : Nat) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    (returned s n).reg r = s.reg r := by
  have save := preservesPlatform_of_targets (wideEnter 640) (by decide +kernel) (by decide +kernel)
  have read := preservesPlatform_of_targets [countLoad] (by decide +kernel) (by decide +kernel)
  have guard := preservesPlatform_of_targets blockGate (by decide +kernel) (by decide +kernel)
  have status := preservesPlatform_of_targets [statusWrite] (by decide +kernel) (by decide +kernel)
  have finish := preservesPlatform_of_targets (wideLeave 640) (by decide +kernel) (by decide +kernel)
  exact (finish _ _ h).trans ((status _ _ h).trans ((loop_registers _ _ h _).trans
    ((guard _ _ h).trans ((read _ _ h).trans (save _ _ h)))))

end Crypto.SHA512Blocks.RISCV64
