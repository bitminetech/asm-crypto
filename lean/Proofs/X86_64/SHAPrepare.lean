import Proofs.X86_64.SHARoundGroup

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256

def loadMessage (g : Fin 16) : X86.Instr :=
  ⟨.vload .dqu (scheduleRegister g.val)
    { base := some .rdx, disp := BitVec.ofNat 64 (16 * g.val) },
    if g.val = 0 then 4 else 5⟩

def swapMessage (g : Fin 16) : X86.Instr :=
  ⟨.vshufb (scheduleRegister g.val) .x8, 6⟩

def loadConstant (g : Fin 16) : X86.Instr :=
  ⟨.vload .dqa .x0 { base := some .rax, disp := BitVec.ofNat 64 (16 * g.val) - 128 },
    if g.val = 8 then 4 else 5⟩

def addMessage (g : Fin 16) : X86.Instr := ⟨.vbin .addd .x0 (scheduleRegister g.val), 4⟩

def groupPrepare (g : Fin 16) : List X86.Instr :=
  (if g.val < 4 then [loadMessage g, swapMessage g] else []) ++
    [loadConstant g, addMessage g]

private def groupPrepareOffsets (g : Fin 16) : List Nat :=
  let first := firstRoundOffsets.get g
  let constant := first - (loadConstant g).len - 4
  (if g.val < 4 then [constant - 6 - (loadMessage g).len, constant - 6] else []) ++
    [constant, first - 4]

theorem group_prepare_decodes (g : Fin 16) :
    (groupPrepareOffsets g).mapM (decodeAt image) = some (groupPrepare g) := by
  fin_cases g <;> decide +kernel

theorem load_message_step (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false) :
    X86.step (loadMessage g) s =
      (s.setXmm (scheduleRegister g.val)
        (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val)))).advance (loadMessage g).len := by
  unfold loadMessage X86.step
  rw [running]
  let disp := BitVec.ofNat 64 (16 * g.val)
  let len := if g.val = 0 then 4 else 5
  change (s.setXmm (scheduleRegister g.val) (s.readMem128 (s.regs.get .rdx + 0#64 + disp))).advance len = _
  rw [BitVec.add_zero]

theorem load_constant_step (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false)
    (aligned : X86.aligned16 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = true) :
    X86.step (loadConstant g) s =
      (s.setXmm .x0 (s.readMem128 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)))).advance
        (loadConstant g).len := by
  unfold loadConstant X86.step
  rw [running]
  let disp := BitVec.ofNat 64 (16 * g.val) - 128
  let len := if g.val = 8 then 4 else 5
  change (if !X86.aligned16 (s.regs.get .rax + 0#64 + disp) then
    s.halt (.byDesign "an aligned 128-bit move at an address that is not 16-byte aligned (#GP(0))")
    else (s.setXmm .x0 (s.readMem128 (s.regs.get .rax + 0#64 + disp))).advance len) = _
  rw [BitVec.add_zero, show X86.aligned16 (s.regs.get .rax + disp) = true from aligned]
  rfl

theorem swap_message_step (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false) :
    X86.step (swapMessage g) s =
      (s.setXmm (scheduleRegister g.val)
        (X86.vshufbApply (s.getXmm (scheduleRegister g.val)) (s.getXmm .x8))).advance 6 := by
  unfold swapMessage X86.step
  rw [running]
  rfl

def keyGroup (g : Fin 16) : BitVec 128 :=
  X86.shaPack (EthLib.Cryptography.Hash.Sha256.K[4*g.val+3]!).toBitVec
    (EthLib.Cryptography.Hash.Sha256.K[4*g.val+2]!).toBitVec
    (EthLib.Cryptography.Hash.Sha256.K[4*g.val+1]!).toBitVec
    (EthLib.Cryptography.Hash.Sha256.K[4*g.val]!).toBitVec

private def prepareInput (g : Fin 16) (s : X86.Cpu) : X86.Cpu :=
  if g.val < 4 then
    let dst := scheduleRegister g.val
    let value := X86.vshufbApply
      (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (s.getXmm .x8)
    (((s.setXmm dst (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val)))).advance
      (loadMessage g).len).setXmm dst value).advance 6
  else s

private theorem reg_slot_not (g : Fin 16) :
    scheduleRegister g.val ≠ .x0 ∧ scheduleRegister g.val ≠ .x1 ∧
      scheduleRegister g.val ≠ .x2 ∧ scheduleRegister g.val ≠ .x8 := by
  fin_cases g <;> decide +kernel

private theorem prepare_input_step (g : Fin 16) (s : X86.Cpu) (running : s.stopped = false) :
    (if g.val < 4 then [loadMessage g, swapMessage g] else []).foldl
      (fun cpu instr => X86.step instr cpu) s = prepareInput g s := by
  unfold prepareInput
  split
  · simp only [List.foldl_cons, List.foldl_nil, load_message_step _ _ running, swap_message_step,
      live_write_advance, running, xmm_after_advance, X86.Cpu.getXmm_setXmm_same,
      xmm_write_other _ _ _ _ (reg_slot_not g).2.2.2]
  · rfl

private theorem prepare_input_live (g : Fin 16) (s : X86.Cpu) :
    (prepareInput g s).stopped = s.stopped := by
  unfold prepareInput
  split <;> rfl

private theorem prepare_input_regs (g : Fin 16) (s : X86.Cpu) :
    (prepareInput g s).regs = s.regs := by
  unfold prepareInput
  split <;> rfl

private theorem prepare_input_mem (g : Fin 16) (s : X86.Cpu) :
    (prepareInput g s).mem = s.mem := by
  unfold prepareInput
  split <;> rfl

private theorem prepare_input_keeps (g : Fin 16) (s : X86.Cpu) (r : X86.XmmReg)
    (other : scheduleRegister g.val ≠ r) : (prepareInput g s).getXmm r = s.getXmm r := by
  unfold prepareInput
  split
  · simp only [xmm_after_advance, xmm_write_other _ _ _ _ other]
  · rfl

private theorem prepare_input_word (g : Fin 16) (s : X86.Cpu) (block : Vector (BitVec 32) 16)
    (message : g.val < 4 →
      X86.vshufbApply (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (s.getXmm .x8) =
        scheduleGroup block (4 * g.val))
    (expansion : 4 ≤ g.val → s.getXmm (scheduleRegister g.val) = scheduleGroup block (4 * g.val)) :
    (prepareInput g s).getXmm (scheduleRegister g.val) = scheduleGroup block (4 * g.val) := by
  unfold prepareInput
  split
  · rename_i early
    rw [xmm_after_advance, X86.Cpu.getXmm_setXmm_same]
    exact message early
  · rename_i late
    exact expansion (by omega)

private def prepared (g : Fin 16) (s : X86.Cpu) (key words : BitVec 128) : X86.Cpu :=
  ((prepareInput g s).setXmm .x0 key |>.advance (loadConstant g).len
    |>.setXmm .x0 (X86.vbinApply .addd key words)).advance 4

private theorem read_mem128_frame {s t : X86.Cpu} (same : s.mem = t.mem) (a : X86.Val) :
    s.readMem128 a = t.readMem128 a := by
  simp only [X86.Cpu.readMem128, X86.Cpu.readMem, same]

theorem prepare_group_execute (g : Fin 16) (s : X86.Cpu) (block : Vector (BitVec 32) 16)
    (running : s.stopped = false)
    (aligned : X86.aligned16 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = true)
    (constant : s.readMem128 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = keyGroup g)
    (message : g.val < 4 →
      X86.vshufbApply (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (s.getXmm .x8) =
        scheduleGroup block (4 * g.val))
    (expansion : 4 ≤ g.val → s.getXmm (scheduleRegister g.val) = scheduleGroup block (4 * g.val)) :
    let out := (groupPrepare g).foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.mem = s.mem ∧ out.regs = s.regs ∧
      out.getXmm .x0 = X86.vbinApply .addd (keyGroup g) (scheduleGroup block (4 * g.val)) ∧
      out.getXmm (scheduleRegister g.val) = scheduleGroup block (4 * g.val) ∧
      ∀ r, r ≠ .x0 → (g.val < 4 → scheduleRegister g.val ≠ r) → out.getXmm r = s.getXmm r := by
  let mid := prepareInput g s
  let key := keyGroup g
  let words := scheduleGroup block (4 * g.val)
  have live : mid.stopped = false := (prepare_input_live _ _).trans running
  have alignMid : X86.aligned16 (mid.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = true := by
    change X86.aligned16 ((prepareInput g s).regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = true
    rw [prepare_input_regs]
    exact aligned
  have keyMid : mid.readMem128 (mid.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = key := by
    change (prepareInput g s).readMem128 ((prepareInput g s).regs.get .rax +
      (BitVec.ofNat 64 (16 * g.val) - 128)) = key
    rw [prepare_input_regs, read_mem128_frame (prepare_input_mem g s)]
    exact constant
  have fullWord : mid.getXmm (scheduleRegister g.val) = words :=
    prepare_input_word _ _ _ message expansion
  have ran : (groupPrepare g).foldl (fun cpu instr => X86.step instr cpu) s =
      prepared g s key words := by
    rw [groupPrepare, List.foldl_append, prepare_input_step _ _ running]
    change X86.step (addMessage g) (X86.step (loadConstant g) mid) = _
    rw [load_constant_step _ _ live alignMid, keyMid]
    simp only [addMessage, add_register_step, live_write_advance, live, xmm_after_advance,
      X86.Cpu.getXmm_setXmm_same, xmm_write_other _ _ _ _ (reg_slot_not g).1.symm, fullWord]
    rfl
  rw [ran]
  change (prepared g s key words).stopped = false ∧ (prepared g s key words).mem = s.mem ∧
    (prepared g s key words).regs = s.regs ∧ (prepared g s key words).getXmm .x0 = _ ∧
    (prepared g s key words).getXmm (scheduleRegister g.val) = _ ∧ _
  refine ⟨live, prepare_input_mem g s, prepare_input_regs g s, ?_, ?_, ?_⟩
  · simp only [prepared, xmm_after_advance, X86.Cpu.getXmm_setXmm_same]
    rfl
  · simp only [prepared, xmm_after_advance, xmm_write_other _ _ _ _ (reg_slot_not g).1.symm]
    exact fullWord
  · intro r not0 keep
    simp only [prepared, xmm_after_advance, xmm_write_other _ _ _ _ not0.symm]
    by_cases load : g.val < 4
    · exact prepare_input_keeps g s r (keep load)
    · simp only [prepareInput, if_neg load]

end Crypto.X86_64.SHA
