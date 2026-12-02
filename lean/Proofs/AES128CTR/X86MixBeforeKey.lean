import Proofs.AES128CTR.X86MixFrame
import Proofs.AES128CTR.X86MixColumnLoop

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

structure MixTargets (base : Val) : Prop where
  rowStore : canonical (mixPC base 0xc6) = true
  rowLoop : canonical (mixPC base 6) = true
  afterColumns : canonical (mixPC base 0x140) = true
  copyLoop : canonical (mixPC base (transferPC false)) = true
  keyLoop : canonical (mixPC base (transferPC true)) = true

structure MixStageFrame (s out : Cpu) : Prop where
  regs : ∀ r, keepRowRegister r → r ≠ .rcx → out.regs.get r = s.regs.get r
  live : out.ms = none
  stable : ∀ p, OutsideMixWrites s p → out.mem.read p = s.mem.read p

theorem MixStageFrame.trans {s t u : Cpu} (head : MixStageFrame s t) (tail : MixStageFrame t u) : MixStageFrame s u := by
  refine ⟨fun r kept other => (tail.regs r kept other).trans (head.regs r kept other), tail.live, ?_⟩
  intro p outside
  have mode : mixColumnsEnabled t = mixColumnsEnabled s := by
    unfold mixColumnsEnabled
    rw [head.regs .rdx (by decide) (by decide)]
  have stable : OutsideMixWrites t p :=
    ⟨by rw [head.regs .rdi (by decide) (by decide)]; exact outside.data,
      fun enabled => by rw [head.regs .rsp (by decide) (by decide)]; exact outside.scratch (mode.symm.trans enabled)⟩
  exact (tail.stable p stable).trans (head.stable p outside)

def mixRowsEnd (s : Cpu) : Cpu := runMixRows s 8
def mixColumnsGuard (s : Cpu) : Cpu := execute (mixColumnGate 0x66#64) (mixRowsEnd s)
def copyMixedColumns (s : Cpu) : Cpu := runTransfers (step mixResetIndex (finishMixColumns s)) false 8
def mixColumnsEnd (s : Cpu) : Cpu :=
  let guard := mixColumnsGuard s
  if mixColumnsEnabled s then copyMixedColumns guard else guard
def mixBeforeKey (s : Cpu) : Cpu := step mixResetIndex (mixColumnsEnd s)

private theorem copy_mixed_columns_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = mixPC base 0xda) (active : mixColumnsEnabled s = true)
    (apart : MixPlaneSeparation (s.regs.get .rdi) (s.regs.get .rsp))
    (loop : canonical (mixPC base (transferPC false)) = true) :
    let out := copyMixedColumns s
    readMixPlanes out .rdi = xorPlanes (readMixPlanes s .rsp) (timesX (readMixPlanes s .rdi)) ∧
    MixStageFrame s out ∧ out.rip = mixPC base 0x140 := by
  let done := finishMixColumns s
  let ready := step mixResetIndex done
  obtain ⟨_, scratch, regs, running, cursor, localFrame⟩ := finish_mix_columns_effect s live apart
  obtain ⟨index, mem, readyLive, readyPC⟩ := mix_reset_effect done running
  have keep (r : GPR) (outside : keepRowRegister r) (other : r ≠ .rcx) : ready.regs.get r = s.regs.get r := by
    change (step mixResetIndex done).regs.get r = _
    rw [index, Regs.get_set_ne _ _ _ _ other.symm]
    exact regs r outside.1 outside.2.2.1
  have count : ready.regs.get .rcx = 0#64 := by
    change (step mixResetIndex done).regs.get .rcx = _
    rw [index, Regs.get_set_same]
  have atCopy : ready.rip = mixPC base (transferPC false) := by
    rw [readyPC, cursor, pc, BitVec.add_assoc]
    exact mix_pc_add base 0xda 87
  have separate : TransferSeparation ready false := by
    unfold TransferSeparation
    change ∀ i j k : Fin 8, 8 ≤ (laneAddress (ready.regs.get .rsp) i + BitVec.ofNat 64 k.val -
      laneAddress (ready.regs.get .rdi) j).toNat
    rw [keep .rsp (by decide) (by decide), keep .rdi (by decide) (by decide)]
    exact apart.scratchOutside
  have temp : readMixPlanes ready .rsp = readMixPlanes done .rsp := by
    unfold readMixPlanes
    rw [mem, index, Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rsp)]
  have result := transfer_progress base ready false 8 (by decide) readyLive count atCopy loop separate
  refine ⟨?_, ⟨fun r outside other => (result.regs r outside.1 other).trans (keep r outside other), result.live, ?_⟩, result.pc⟩
  · funext i
    unfold copyMixedColumns
    rw [result.data, if_pos i.isLt]
    change readMixPlanes ready .rsp i = _
    rw [temp, scratch]
  · intro p outside
    have distance : 64 ≤ (p - ready.regs.get .rdi).toNat := by
      rw [keep .rdi (by decide) (by decide)]
      exact outside.data
    exact (result.frame p distance).trans (by rw [mem]; exact localFrame p (outside.scratch active))

private theorem combine_columns (data : Planes 64) :
    xorPlanes (fun i => rowScratchValue (data i)) (timesX (fun i => rowDataValue true (data i))) =
      mixColumns (fun i => shiftRowsPlane (data i)) := by
  funext i
  let shifted := fun j : Fin 8 => shiftRowsPlane (data j)
  let rotated := fun j => rotateOne (shifted j)
  let difference := fun j => shifted j ^^^ rotated j
  change (rotated i ^^^ rotateTwo (difference i)) ^^^ timesX difference i =
    (timesX difference i ^^^ rotated i) ^^^ rotateTwo (difference i)
  ac_rfl

set_option maxRecDepth 8192 in
theorem mix_before_key_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = mixPC base 6)
    (count : s.regs.get .rcx = 0#64) (rows : ShiftRowsLiterals base s.mem) (rotations : RotationLiterals base s.mem)
    (targets : MixTargets base) (access : MixRowsMemory base s) :
    let out := mixBeforeKey s
    let shifted := fun i => shiftRowsPlane (readMixPlanes s .rdi i)
    readMixPlanes out .rdi = (if mixColumnsEnabled s then mixColumns shifted else shifted) ∧
    MixStageFrame s out ∧ out.regs.get .rcx = 0#64 ∧ out.rip = mixPC base (transferPC true) := by
  let endRows := mixRowsEnd s
  let guard := mixColumnsGuard s
  have ran := mix_rows_effect base s 8 (by decide) live pc count rows rotations targets.rowStore targets.rowLoop access
  have rowCursor : endRows.rip = mixPC base 0xd5 := ran.pc
  have gatePC : canonical (endRows.rip + (5#64 + 0x66#64)) = true := by
    rw [rowCursor, show 5#64 + 0x66#64 = BitVec.ofNat 64 107 from rfl, mix_pc_add]
    exact targets.afterColumns
  obtain ⟨afterPC, guardRegs, guardMem, guardLive⟩ := mix_column_gate_effect endRows 0x66#64 ran.live gatePC
  have guardFrame : MixStageFrame s guard :=
    ⟨fun r h other => (congrArg (·.get r) guardRegs).trans (ran.regs r h other), guardLive,
      fun p outside => (congrArg (fun m : Mem => m.read p) guardMem).trans (ran.frame p outside)⟩
  have guardMode : mixColumnsEnabled guard = mixColumnsEnabled s := by
    unfold mixColumnsEnabled
    rw [guardFrame.regs .rdx (by decide) (by decide)]
  have modeReg : endRows.regs.get .rdx = s.regs.get .rdx := ran.regs .rdx (by decide) (by decide)
  have planes (r : GPR) : readMixPlanes guard r = readMixPlanes endRows r := by
    unfold readMixPlanes
    rw [show guard.regs = endRows.regs from guardRegs, show guard.mem = endRows.mem from guardMem]
  have gateCursor : guard.rip = mixPC base (if mixColumnsEnabled s then 0xda else 0x140) := by
    change (execute (mixColumnGate 0x66#64) endRows).rip = _
    rw [afterPC, modeReg, rowCursor]
    by_cases last : s.regs.get .rdx = 0#64
    · have disabled : ¬ mixColumnsEnabled s = true := by simp [mixColumnsEnabled, last]
      rw [if_pos last, if_neg disabled]
      exact mix_pc_add base 0xd5 107
    · rw [if_neg last]
      have active : mixColumnsEnabled s = true := by simp [mixColumnsEnabled, last]
      rw [if_pos active]
      exact mix_pc_add base 0xd5 5
  have staged : let out := mixColumnsEnd s
      readMixPlanes out .rdi = (if mixColumnsEnabled s then mixColumns (fun i => shiftRowsPlane (readMixPlanes s .rdi i))
        else fun i => shiftRowsPlane (readMixPlanes s .rdi i)) ∧
      MixStageFrame s out ∧ out.rip = mixPC base 0x140 := by
    unfold mixColumnsEnd
    by_cases active : mixColumnsEnabled s = true
    · simp only [if_pos active]
      have valid : MixPlaneSeparation (guard.regs.get .rdi) (guard.regs.get .rsp) := by
        rw [guardFrame.regs .rdi (by decide) (by decide), guardFrame.regs .rsp (by decide) (by decide)]
        exact access.separate active
      have start : guard.rip = mixPC base 0xda := by rw [gateCursor, if_pos active]
      obtain ⟨data, frame, cursor⟩ := copy_mixed_columns_effect guard base guardFrame.live start (guardMode.trans active) valid targets.copyLoop
      have words : readMixPlanes endRows .rdi = fun i => rowDataValue true (readMixPlanes s .rdi i) := by
        funext i
        change readMixPlanes (runMixRows s 8) .rdi i = _
        rw [ran.data i, if_pos i.isLt, active]
      have scratch : readMixPlanes endRows .rsp = fun i => rowScratchValue (readMixPlanes s .rdi i) := by
        funext i
        change readMixPlanes (runMixRows s 8) .rsp i = _
        rw [ran.scratch active i, if_pos i.isLt]
      refine ⟨?_, guardFrame.trans frame, cursor⟩
      rw [data, planes .rsp, planes .rdi, words, scratch, combine_columns]
    · simp only [if_neg active]
      refine ⟨?_, guardFrame, by rw [gateCursor, if_neg active]⟩
      rw [planes]
      funext i
      change readMixPlanes (runMixRows s 8) .rdi i = _
      rw [ran.data i, if_pos i.isLt, rowDataValue, if_neg active]
  let done := mixColumnsEnd s
  obtain ⟨block, frame, cursor⟩ := staged
  obtain ⟨regs, mem, running, after⟩ := mix_reset_effect done frame.live
  change readMixPlanes (step mixResetIndex done) .rdi = _ ∧ _
  refine ⟨?_, ⟨?_, running, ?_⟩, ?_, ?_⟩
  · unfold readMixPlanes
    rw [mem, regs, Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rdi)]
    exact block
  · intro r kept other
    change (step mixResetIndex done).regs.get r = _
    rw [regs, Regs.get_set_ne _ _ _ _ other.symm]
    exact frame.regs r kept other
  · intro p outside
    change (step mixResetIndex done).mem.read p = _
    rw [mem]
    exact frame.stable p outside
  · change (step mixResetIndex done).regs.get .rcx = _
    rw [regs, Regs.get_set_same]
  · change (step mixResetIndex done).rip = _
    rw [after, cursor]
    exact mix_pc_add base 0x140 2

end Crypto.AES128CTR.X86_64
