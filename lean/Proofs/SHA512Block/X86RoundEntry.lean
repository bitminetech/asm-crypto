import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86FeedForward
import Proofs.SHA512Block.X86InputLoop
import Proofs.SHA512Block.X86ScheduleLoop

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (project decodeAt)

def loadHashWord (i : Nat) : Instr :=
  ⟨.mov .q (.reg (feedReg i)) (.mem {base := some .rdi, disp := BitVec.ofNat 64 (8 * i)}),
    if i = 0 then 3 else 4⟩

def roundSetupTail : List Instr :=
    [⟨.lea .q .rcx {ripRel := true, disp := 0x3bc#64}, 7⟩,
      ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩]

def roundSetup : List Instr := (List.range 8).map loadHashWord ++ roundSetupTail

def roundSetupImage := (Crypto.SHA512Blocks.Image.X86_64.drop 41).take 10

theorem roundSetup_decodes :
    roundSetupImage.mapM (fun bytes => decodeAt bytes 0) = some roundSetup := by decide +kernel

structure RoundSetupView (s out : Cpu) : Prop where
  memory : out.mem = s.mem
  awake : out.ms = none
  hash : workingState (project out) = inputHash s
  table : out.regs.get .rcx = s.rip + 994#64
  counter : out.regs.get .rbp = 0#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  hashPtr : out.regs.get .rdi = s.regs.get .rdi
  pc : out.rip = s.rip + 40#64

private theorem loadHashWord_effect (s : Cpu) (awake : s.ms = none) (i : Nat) :
    step (loadHashWord i) s = {s with
      regs := s.regs.set (feedReg i) (s.mem.readSize .q (digestWordAddress s i))
      rip := s.rip + BitVec.ofNat 64 (loadHashWord i).len} := by
  simp [loadHashWord, digestWordAddress, hashAddress, X86.step, Cpu.stopped, awake, Cpu.setRip,
    Cpu.setReg, Cpu.readMem, Cpu.readOperand, Cpu.writeOperand,
    Operand.isMem, wellFormed2, Value.writeView_q, Ea.addr, Ea.offset]

theorem appendRun (a b : List Instr) (s : Cpu) : run (a ++ b) s = run b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (step a s)

private theorem injectReg : ∀ i j : Fin 8, feedReg i.val = feedReg j.val ↔ i = j := by decide +kernel

private theorem safeReg : ∀ i : Fin 8, feedReg i.val ≠ .rdi ∧ feedReg i.val ≠ .rsp ∧
    feedReg i.val ≠ .rcx ∧ feedReg i.val ≠ .rbp := by decide +kernel

def hashPrefix (s : Cpu) (n : Nat) := run ((List.range n).map loadHashWord) s

theorem prefix_load (s : Cpu) (awake : s.ms = none) (n : Nat) (bound : n ≤ 8) :
    let t := hashPrefix s n
    t.mem = s.mem ∧ t.ms = none ∧ t.regs.get .rdi = s.regs.get .rdi ∧
      t.regs.get .rsp = s.regs.get .rsp ∧
      t.rip = s.rip + BitVec.ofNat 64 (4 * n - if n = 0 then 0 else 1) ∧
      (∀ i : Fin 8, i.val < n → t.regs.get (feedReg i.val) = s.mem.readSize .q (digestWordAddress s i.val)) := by
  induction n with
  | zero => exact ⟨rfl, awake, rfl, rfl, by simp [hashPrefix, run], fun _ h => by omega⟩
  | succ n ih =>
    let t := hashPrefix s n
    have prev := ih (by omega)
    have stepEq : hashPrefix s (n + 1) = step (loadHashWord n) t := by
      rw [hashPrefix, List.range_succ, List.map_append, appendRun, List.map_singleton]
      rfl
    dsimp only
    rw [stepEq, loadHashWord_effect t prev.2.1]
    have savedPtr : t.regs.get .rdi = s.regs.get .rdi := prev.2.2.1
    have savedMem : t.mem = s.mem := prev.1
    have located : digestWordAddress t n = digestWordAddress s n := by
      simp only [digestWordAddress, hashAddress, savedPtr]
    have iFit : n < 8 := by omega
    have diff := safeReg ⟨n, iFit⟩
    simp only [Regs.get_set_ne _ _ _ _ diff.1, Regs.get_set_ne _ _ _ _ diff.2.1]
    refine ⟨prev.1, prev.2.1, prev.2.2.1, prev.2.2.2.1, ?_, ?_⟩
    · rw [prev.2.2.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
      have sizes : (4 * n - (if n = 0 then 0 else 1)) + (loadHashWord n).len =
          4 * (n + 1) - (if n + 1 = 0 then 0 else 1) := by
        by_cases first : n = 0
        · subst n
          rfl
        · simp only [loadHashWord, first, if_false, Nat.succ_ne_zero]
          omega
      rw [sizes]
    · intro i earlier
      by_cases this : i.val = n
      · simp [this, Regs.get_set_same, located, savedMem]
      · have diffReg : feedReg n ≠ feedReg i.val := by
          intro eq
          have same := (injectReg ⟨n, iFit⟩ i).mp eq
          exact this (congrArg Fin.val same).symm
        rw [Regs.get_set_ne _ _ _ _ diffReg]
        exact prev.2.2.2.2.2 i (by omega)

theorem tableAddress_effect (s : Cpu) (awake : s.ms = none) :
    step ⟨.lea .q .rcx {ripRel := true, disp := 0x3bc#64}, 7⟩ s =
      {s with regs := s.regs.set .rcx (s.rip + 963#64), rip := s.rip + 7#64} := by
  simp [X86.step, Cpu.stopped, awake, Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset,
    Value.writeView_q, BitVec.add_assoc]

set_option maxHeartbeats 1500000 in
private theorem clearIndex_effect (s : Cpu) (awake : s.ms = none) :
    let out := step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ s
    out.regs = s.regs.set .rbp 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 2#64 := by
  simp [X86.step, Cpu.stopped, awake, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setFlags, Operand.isMem, wellFormed2, Value.trunc, Value.writeView]

private theorem setupTail_effect (s : Cpu) (awake : s.ms = none) :
    let out := run roundSetupTail s
    out.regs = (s.regs.set .rcx (s.rip + 963#64)).set .rbp 0#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 9#64 := by
  let t : Cpu := {s with regs := s.regs.set .rcx (s.rip + 963#64), rip := s.rip + 7#64}
  have shape : run roundSetupTail s = step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ t := by
    change step _ (step ⟨.lea .q .rcx {ripRel := true, disp := 0x3bc#64}, 7⟩ s) = _
    rw [tableAddress_effect s awake]
  rw [shape]
  have effect := clearIndex_effect t awake
  exact ⟨effect.1, effect.2.1, effect.2.2.1, effect.2.2.2.trans (by
    change s.rip + 7#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem roundSetup_effect (s : Cpu) (awake : s.ms = none) :
    RoundSetupView s (run roundSetup s) := by
  let t := hashPrefix s 8
  let out := run roundSetupTail t
  have progress := prefix_load s awake 8 (by decide)
  have finish := setupTail_effect t progress.2.1
  have pc : t.rip = s.rip + 31#64 := progress.2.2.2.2.1
  have regs := finish.1
  have preserved (r : GPR) (notIndex : .rbp ≠ r) (notTable : .rcx ≠ r) :
      out.regs.get r = t.regs.get r := by
    change (run roundSetupTail t).regs.get r = _
    rw [regs, Regs.get_set_ne _ _ _ _ notIndex, Regs.get_set_ne _ _ _ _ notTable]
  rw [roundSetup, appendRun]
  change RoundSetupView s out
  refine ⟨finish.2.1.trans progress.1, finish.2.2.1, ?_, ?_, ?_,
    (preserved .rsp (by decide) (by decide)).trans progress.2.2.2.1,
    (preserved .rdi (by decide) (by decide)).trans progress.2.2.1, ?_⟩
  · have word (i : Fin 8) : out.regs.get (feedReg i.val) = s.mem.readSize .q (digestWordAddress s i.val) :=
      (preserved _ (Ne.symm (safeReg i).2.2.2) (Ne.symm (safeReg i).2.2.1)).trans
        (progress.2.2.2.2.2 i i.isLt)
    change workingState (project out) = inputHash s
    dsimp only [workingState, project, inputHash]
    congr 1
    all_goals first | exact word ⟨0, by decide⟩ | exact word ⟨1, by decide⟩ |
      exact word ⟨2, by decide⟩ | exact word ⟨3, by decide⟩ | exact word ⟨4, by decide⟩ |
      exact word ⟨5, by decide⟩ | exact word ⟨6, by decide⟩ | exact word ⟨7, by decide⟩
  · change (run roundSetupTail t).regs.get .rcx = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rcx),
      Regs.get_set_same, pc, BitVec.add_assoc]
    rfl
  · change (run roundSetupTail t).regs.get .rbp = _
    rw [regs, Regs.get_set_same]
  · change (run roundSetupTail t).rip = _
    rw [finish.2.2.2, pc, BitVec.add_assoc]
    rfl

end Crypto.SHA512Block.X86_64
