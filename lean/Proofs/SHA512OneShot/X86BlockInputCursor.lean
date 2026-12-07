import Proofs.SHA512Block.X86CompressionInput
import Proofs.SHA512OneShot.X86BlockLoopControl

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.SHA512Block.X86_64

private theorem appendRun (front back : List Instr) (s : Cpu) :
    run (front ++ back) s = run back (run front s) := by simp [run, List.foldl_append]

private theorem hashPrefix_keeps_source (s : Cpu) (live : s.ms = none) (n : Nat) (bounded : n ≤ 8) :
    (hashPrefix s n).regs.get .rsi = s.regs.get .rsi := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := hashPrefix s n
    have still : mid.ms = none := (prefix_load s live n (by omega)).2.1
    have stepEq : hashPrefix s (n + 1) = step (loadHashWord n) mid := by
      rw [hashPrefix, List.range_succ, List.map_append, appendRun, List.map_singleton]
      rfl
    have distinct : ∀ i : Fin 8, feedReg i.val ≠ .rsi := by decide +kernel
    have saved : feedReg n ≠ .rsi := distinct ⟨n, by omega⟩
    have preserved : (step (loadHashWord n) mid).regs.get .rsi = mid.regs.get .rsi := by
      simp [loadHashWord, X86.step, Cpu.stopped, still, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
        Cpu.setRip, Cpu.setReg, wellFormed2, Operand.isMem, Value.writeView_q, Regs.get_set_ne, saved]
    exact (congrArg (fun state => state.regs.get .rsi) stepEq).trans (preserved.trans (ih (by omega)))

private theorem roundSetup_keeps_source (s : Cpu) (live : s.ms = none) :
    (run roundSetup s).regs.get .rsi = s.regs.get .rsi := by
  let mid := hashPrefix s 8
  have still : mid.ms = none := (prefix_load s live 8 (by decide)).2.1
  rw [roundSetup, appendRun]
  change (run roundSetupTail mid).regs.get .rsi = _
  have tail : (run roundSetupTail mid).regs.get .rsi = mid.regs.get .rsi := by
    let addr : Instr := ⟨.lea .q .rcx {ripRel := true, disp := 0x3bc#64}, 7⟩
    let clear : Instr := ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
    let staged : Cpu := {mid with regs := mid.regs.set .rcx (mid.rip + 963#64), rip := mid.rip + 7#64}
    have shape : run roundSetupTail mid = step clear staged := by
      change step clear (step addr mid) = _
      rw [show step addr mid = staged from tableAddress_effect mid still]
    have liveStaged : staged.ms = none := still
    rw [shape]
    change (step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ staged).regs.get .rsi = _
    rw [step_xor_reg_reg _ _ _ liveStaged]
    simp [staged, Value.writeView, Value.trunc, Regs.get_set_ne]
  exact tail.trans (hashPrefix_keeps_source s live 8 (by decide))

private theorem rounds_keep_source (s : Cpu) (live : s.ms = none)
    (counter : s.regs.get .rbp = 0#64) (code : canonical s.rip = true) :
    (runGroups s 10).regs.get .rsi = s.regs.get .rsi :=
  runGroups_keeps_reg s live counter code 10 (by decide) .rsi (by decide) (by decide +kernel)

private theorem feed_keeps_source (s : Cpu) (live : s.ms = none) :
    (feedForward s 8).regs.get .rsi = s.regs.get .rsi :=
  congrArg (fun regs : Regs => regs.get .rsi) (feedForward_effect s live 8 (by decide)).1

private theorem compressionRounds (s : Cpu) (ready : CompressionInput s) :
    (runGroups (roundsEntry s) 10).ms = none ∧
      (runGroups (roundsEntry s) 10).regs.get .rsi = s.regs.get .rsi := by
  let expanded := expandedSchedule s
  let enter := roundsEntry s
  have unpack := unpackRun_effect s ready.input 16 (by decide)
  have staged := expandedSchedule_view s ready
  have setup : RoundSetupView expanded enter := roundSetup_effect expanded staged.live
  have code : canonical enter.rip = true := by
    rw [show enter.rip = _ from compressorEntry_pc s ready]
    exact ready.roundPC
  have early : enter.regs.get .rsi = s.regs.get .rsi :=
    (roundSetup_keeps_source expanded staged.live).trans (staged.source.trans unpack.source)
  have through := rounds_keep_source enter setup.awake setup.counter code
  exact ⟨(runGroups_effect enter setup.awake setup.counter code 10 (by decide)).live, through.trans early⟩

theorem body_keeps_source (s : Cpu) (ready : CompressionInput s) :
    (compressorDigest s).regs.get .rsi = s.regs.get .rsi := by
  have view := compressionRounds s ready
  unfold compressorDigest
  exact (feed_keeps_source (runGroups (roundsEntry s) 10) view.1).trans view.2

end Crypto.SHA512OneShot.X86_64
