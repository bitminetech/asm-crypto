import Proofs.SHA512OneShot.RISCV64BlockLoopControl
import Proofs.SHA512Block.RISCV64CompressionFrame

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64

private theorem schedule_keeps_message (n : Nat) (s : CPU) :
    (runSchedule n s).reg 11#5 = s.reg 11#5 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (runSchedule n (execute scheduleIteration s)).reg 11#5 = _
    exact (ih _).trans (run_reg_kept 11#5 _ _ (by decide +kernel))

set_option maxRecDepth 16384 in
private theorem groups_keep_message (n : Nat) (s : CPU) :
    (runGroups n s).reg 11#5 = s.reg 11#5 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let working := execute (groupPrefix 8) s
    let next := execute groupBackEdge working
    change (runGroups n next).reg 11#5 = _
    exact (ih next).trans ((run_reg_kept 11#5 _ working (by decide +kernel)).trans
      (group_control s).2.2.2.2.1)

set_option maxRecDepth 16384 in
theorem blockCore_messageCursor (s : CPU) (block : Block) (ready : CoreInput s block) :
    (blockCore s).reg 11#5 = s.reg 11#5 + 128#64 := by
  have parsed := (loadWords_effect s ready.layout ready.counter 16 (by decide)).source
  have started : (blockScheduleStart s).reg 11#5 = (blockParsed s).reg 11#5 :=
    run_reg_kept 11#5 [scheduleStartCode] _ (by decide +kernel)
  have scheduled := schedule_keeps_message 64 (blockScheduleStart s)
  have entered : (blockRoundsStart s).reg 11#5 = (blockScheduled s).reg 11#5 :=
    run_reg_kept 11#5 roundEntryCode _ (by decide +kernel)
  have rounds := groups_keep_message 10 (blockRoundsStart s)
  have fed : (blockCore s).reg 11#5 = (blockRoundsDone s).reg 11#5 :=
    run_reg_kept 11#5 (feedWords 8) _ (by decide +kernel)
  exact fed.trans (rounds.trans (entered.trans (scheduled.trans (started.trans parsed))))

set_option maxRecDepth 8192 in
theorem blockLatch_messageCursor (s : CPU) (block : Block) (ready : CoreInput s block) (remaining : Nat)
    (fit : remaining < 2 ^ 64) (counter : s.reg 12#5 = BitVec.ofNat 64 (remaining + 1)) :
    (execute oneBlockTail (blockCore s)).reg 11#5 = s.reg 11#5 + 128#64 := by
  have core := blockCore_control s block ready
  have branch := countdown_view (blockCore s) 12#5 (-0x584#64) (by decide) remaining fit
    (core.2.2.2.trans counter)
  exact (branch.2.1 11#5 (by decide)).trans (blockCore_messageCursor s block ready)

end Crypto.SHA512OneShot.RISCV64
