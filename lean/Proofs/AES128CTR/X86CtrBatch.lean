import Proofs.AES128CTR.X86CtrStage
import Proofs.AES128CTR.CounterBatch

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (CTRIncrement)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def ctrStageStep (s : Cpu) (mode : CTRIncrement) : Cpu :=
  execute ctrStageLatch (ctrIncrement (execute storeCounterCode s) mode)

def ctrStageKeeps (r : GPR) : Prop :=
  r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .r14 ∧ r ≠ .r15

structure CtrBatchTargets (base : Val) : Prop where
  low : canonical (ctrXorPC base 0x5e) = true
  incremented : canonical (ctrXorPC base 0x6f) = true
  repeatStage : canonical (ctrXorPC base 0x37) = true

structure CtrStageResult (base : Val) (s out : Cpu) (mode : CTRIncrement) (n : Fin 4) : Prop where
  bytes : byteView out.mem = ((byteView s.mem).write64 (counterDestination s) (Arm64.rev64 (counterRegisters s).high)).write64
    (counterDestination s + 8#64) (Arm64.rev64 (counterRegisters s).low)
  nextCounter : counterRegisters out = (counterRegisters s).advance mode
  index : out.regs.get .rcx = BitVec.ofNat 64 (16 * (n.val + 1))
  registers : ∀ r, ctrStageKeeps r → out.regs.get r = s.regs.get r
  modeWord : out.mem.readSize .q (ctrModeAddress out) = ctrModeWord mode
  live : out.ms = none
  pc : out.rip = ctrXorPC base (if n.val + 1 < 4 then 0x37 else 0x77)

private theorem mode_outside_stage_write (s : Cpu) (n : Fin 4)
    (index : s.regs.get .rcx = BitVec.ofNat 64 (16 * n.val)) (j : Nat) (hj : j < 8) (half : Fin 2) :
    8 ≤ (ctrModeAddress s + BitVec.ofNat 64 j - (counterDestination s + BitVec.ofNat 64 (8 * half.val))).toNat := by
  unfold ctrModeAddress counterDestination
  rw [index, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.bv_add_sub_add_left, BitVec.toNat_sub]
  have hi := n.isLt
  have hb := half.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 + j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16 * n.val + 8 * half.val < 2 ^ 64)]
  omega

theorem staged_mode_word (s staged : Cpu) (n : Fin 4)
    (index : s.regs.get .rcx = BitVec.ofNat 64 (16 * n.val))
    (stack : staged.regs.get .rsp = s.regs.get .rsp)
    (mem : staged.mem = (s.mem.writeSize .q (counterDestination s) (Arm64.rev64 (s.regs.get .r14))).writeSize .q
      (counterDestination s + 8#64) (Arm64.rev64 (s.regs.get .r15))) :
    staged.mem.readSize .q (ctrModeAddress staged) = s.mem.readSize .q (ctrModeAddress s) := by
  have address : ctrModeAddress staged = ctrModeAddress s := by unfold ctrModeAddress; rw [stack]
  rw [address, mem]
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  exact (store64_outside _ _ _ _ (mode_outside_stage_write s n index j hj 1)).trans
    (store64_outside _ _ _ _ (by
      simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 2).val) = 0#64 from rfl, BitVec.add_zero] using
        mode_outside_stage_write s n index j hj 0))

attribute [local irreducible] execute ctrIncrement

set_option maxRecDepth 8192 in
theorem ctr_stage_step_effect (base : Val) (s : Cpu) (mode : CTRIncrement) (n : Fin 4)
    (index : s.regs.get .rcx = BitVec.ofNat 64 (16 * n.val)) (value : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x37) (targets : CtrBatchTargets base) :
    CtrStageResult base s (ctrStageStep s mode) mode n := by
  let staged := execute storeCounterCode s
  let next := ctrIncrement staged mode
  let out := execute ctrStageLatch next
  obtain ⟨memory, counter, cursor, active, stack, count, preserved⟩ := store_counter_effect s live
  have marker : staged.mem.readSize .q (ctrModeAddress staged) = ctrModeWord mode :=
    (staged_mode_word s staged n index stack memory).trans value
  have atGate : staged.rip = ctrXorPC base 0x4c := by
    rw [show staged.rip = s.rip + 21#64 from cursor, pc]
    exact ctr_pc_plus base 0x37 21
  obtain ⟨advanced, incRegs, incMem, incLive, incPC⟩ :=
    ctr_increment_effect base staged mode active atGate marker targets.low targets.incremented
  have nextIndex : next.regs.get .rcx = BitVec.ofNat 64 (16 * n.val) :=
    (incRegs .rcx (by decide) (by decide) (by decide)).trans (count.trans index)
  obtain ⟨outRegs, outMem, running, exit⟩ := ctr_stage_latch_effect base next n incLive incPC nextIndex targets.repeatStage
  have written : out.mem = staged.mem := outMem.trans incMem
  have keep (r : GPR) (outside : ctrStageKeeps r) : out.regs.get r = s.regs.get r := by
    change (execute ctrStageLatch next).regs.get r = _
    rw [outRegs, Regs.get_set_ne _ _ _ _ outside.2.1.symm]
    exact (incRegs r outside.2.2.2.1 outside.2.2.2.2 outside.2.2.1).trans (preserved r outside.1)
  change CtrStageResult base s out mode n
  refine ⟨?_, ?_, ?_, keep, ?_, running, exit⟩
  · rw [show out.mem = staged.mem from written, show staged.mem = _ from memory, byteView_write64, byteView_write64]
    rfl
  · have same : counterRegisters out = counterRegisters next := by
      unfold counterRegisters
      rw [show out.regs = _ from outRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.r14),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.r15)]
    exact same.trans (advanced.trans (congrArg (·.advance mode) counter))
  · change out.regs.get .rcx = _
    rw [show out.regs = _ from outRegs, Regs.get_set_same]
  · have same : ctrModeAddress out = ctrModeAddress staged := by
      unfold ctrModeAddress
      rw [keep .rsp (by unfold ctrStageKeeps; decide), stack]
    rw [show out.mem = staged.mem from written, same]
    exact marker

def ctrStageBatch (s : Cpu) (mode : CTRIncrement) : Nat → Cpu
  | 0 => s
  | n + 1 => ctrStageStep (ctrStageBatch s mode n) mode

private def stageWord (counter : CounterWords) (mode : CTRIncrement) (i : Nat) : Val :=
  batchWords counter mode (Fin.ofNat 8 i)

structure CtrBatchResult (base : Val) (s out : Cpu) (mode : CTRIncrement) (n : Nat) : Prop where
  bytes : byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp) (stageWord (counterRegisters s) mode) (2 * n)
  nextCounter : counterRegisters out = Nat.repeat (fun c => CounterWords.advance c mode) n (counterRegisters s)
  index : out.regs.get .rcx = BitVec.ofNat 64 (16 * n)
  registers : ∀ r, ctrStageKeeps r → out.regs.get r = s.regs.get r
  modeWord : out.mem.readSize .q (ctrModeAddress out) = ctrModeWord mode
  live : out.ms = none
  pc : out.rip = ctrXorPC base (if n = 4 then 0x77 else 0x37)

private theorem stage_word_pair (base : Val) (s prior : Cpu) (mode : CTRIncrement) (n : Nat) (inside : n < 4)
    (before : CtrBatchResult base s prior mode n) :
    stageWord (counterRegisters s) mode (2 * n) = Arm64.rev64 (counterRegisters prior).high ∧
    stageWord (counterRegisters s) mode (2 * n + 1) = Arm64.rev64 (counterRegisters prior).low := by
  have high : (Fin.ofNat 8 (2 * n)).val = 2 * n := Nat.mod_eq_of_lt (by omega)
  have low : (Fin.ofNat 8 (2 * n + 1)).val = 2 * n + 1 := Nat.mod_eq_of_lt (by omega)
  simp only [stageWord, batchWords, high, low, show 2 * n % 2 = 0 by omega,
    show (2 * n + 1) % 2 = 1 by omega, show 2 * n / 2 = n by omega,
    show (2 * n + 1) / 2 = n by omega, if_true, Nat.one_ne_zero, if_false]
  exact ⟨congrArg (fun c : CounterWords => Arm64.rev64 c.high) before.nextCounter.symm,
    congrArg (fun c : CounterWords => Arm64.rev64 c.low) before.nextCounter.symm⟩

attribute [local irreducible] ctrStageStep

theorem ctr_stage_batch_effect (base : Val) (s : Cpu) (mode : CTRIncrement) (n : Nat) (bound : n ≤ 4)
    (index : s.regs.get .rcx = 0#64) (value : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x37) (targets : CtrBatchTargets base) :
    CtrBatchResult base s (ctrStageBatch s mode n) mode n := by
  induction n with
  | zero => exact ⟨rfl, rfl, index, fun _ _ => rfl, value, live, pc⟩
  | succ n ih =>
    let prior := ctrStageBatch s mode n
    let i : Fin 4 := ⟨n, by omega⟩
    have before : CtrBatchResult base s prior mode n := ih (by omega)
    have atStore : prior.rip = ctrXorPC base 0x37 := by
      rw [before.pc, if_neg (by omega : n ≠ 4)]
    have last := ctr_stage_step_effect base prior mode i before.index before.modeWord before.live atStore targets
    change CtrBatchResult base s (ctrStageStep prior mode) mode (n + 1)
    refine ⟨?_, ?_, last.index, fun r keep => (last.registers r keep).trans (before.registers r keep),
      last.modeWord, last.live, ?_⟩
    · have first : s.regs.get .rsp + BitVec.ofNat 64 (8 * (2 * n)) = counterDestination prior := by
        rw [counterDestination, before.registers .rsp (by unfold ctrStageKeeps; decide), before.index, show 8 * (2 * n) = 16 * n by omega]
      have second : s.regs.get .rsp + BitVec.ofNat 64 (8 * (2 * n + 1)) = counterDestination prior + 8#64 := by
        rw [← first, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (2 * n + 1) = 8 * (2 * n) + 8 by omega]
      obtain ⟨high, low⟩ := stage_word_pair base s prior mode n i.isLt before
      rw [last.bytes, before.bytes, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        writeWords, writeWords, first, second, high, low]
    · rw [last.nextCounter, before.nextCounter]
      rfl
    · rw [last.pc]
      change ctrXorPC base (if n + 1 < 4 then 0x37 else 0x77) = _
      by_cases done : n + 1 = 4
      · simp [done]
      · simp [done, show n + 1 < 4 by omega]

theorem ctr_batch_words (base : Val) (s out : Cpu) (mode : CTRIncrement) (batch : CtrBatchResult base s out mode 4) :
    encryptReadPlanes out (s.regs.get .rsp) = batchWords (counterRegisters s) mode := by
  funext i
  unfold encryptReadPlanes Crypto.AES128CTR.X86_64.laneAddress
  rw [byteView_read64, batch.bytes]
  have word := writeWords_word (byteView s.mem) (s.regs.get .rsp) (stageWord (counterRegisters s) mode) 8 i.val i.isLt (by decide)
  have index : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact word.trans (by rw [stageWord, index])

end Crypto.AES128CTR.X86_64
