import Proofs.X86_64.SHAGroup

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256

def roundsInstructions : Nat → List X86.Instr
  | 0 => []
  | n + 1 => if inside : n < 16 then
      roundsInstructions n ++ groupInstructions ⟨n, inside⟩
    else []

def roundsOffsets : Nat → List Nat
  | 0 => []
  | n + 1 => if inside : n < 16 then roundsOffsets n ++ groupOffsets ⟨n, inside⟩ else []

theorem rounds_decode :
    (roundsOffsets 16).mapM (decodeAt image) = some (roundsInstructions 16) := by
  decide +kernel

def FetchedWords (s : X86.Cpu) (block : Vector (BitVec 32) 16) : Prop :=
  ∀ g : Fin 16,
    X86.aligned16 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = true ∧
    s.readMem128 (s.regs.get .rax + (BitVec.ofNat 64 (16 * g.val) - 128)) = keyGroup g ∧
    (g.val < 4 →
      X86.vshufbApply (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (s.getXmm .x8) =
        fullLane block g.val)

private theorem FetchedWords.frame {s t : X86.Cpu} {block : Vector (BitVec 32) 16}
    (frame : RunningGroup s t) (loaded : FetchedWords s block) : FetchedWords t block := by
  intro g
  simp only [frame.regs, X86.Cpu.readMem128, X86.Cpu.readMem, frame.mem, frame.mask]
  exact loaded g

private theorem RunningGroup.trans {s t u : X86.Cpu}
    (a : RunningGroup s t) (b : RunningGroup t u) : RunningGroup s u :=
  ⟨b.live, b.regs.trans a.regs, b.mem.trans a.mem, b.mask.trans a.mask,
    b.savedABEF.trans a.savedABEF, b.savedCDGH.trans a.savedCDGH⟩

theorem rounds_execute (s : X86.Cpu) (block : Vector (BitVec 32) 16) (initial : Spec.State)
    (running : s.stopped = false) (loaded : FetchedWords s block)
    (first : s.getXmm .x1 = abef initial) (second : s.getXmm .x2 = cdgh initial)
    (n : Nat) (bound : n ≤ 16) :
    let out := (roundsInstructions n).foldl (fun cpu instr => X86.step instr cpu) s
    RunningGroup s out ∧ ScheduleInvariant out block n ∧
      out.getXmm .x1 = abef (Spec.rounds block initial (4 * n)) ∧
      out.getXmm .x2 = cdgh (Spec.rounds block initial (4 * n)) := by
  induction n with
  | zero =>
    refine ⟨⟨running, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, first, second⟩ <;> intro lo <;> omega
  | succ n ih =>
    let g : Fin 16 := ⟨n, by omega⟩
    let m := (roundsInstructions n).foldl (fun cpu instr => X86.step instr cpu) s
    obtain ⟨frame, inv, work1, work2⟩ := ih (by omega)
    obtain ⟨aligned, keys, words⟩ := loaded.frame frame g
    obtain ⟨stage, eq1, eq2⟩ := group_executes_rounds g m block initial frame.live inv work1 work2 aligned keys words
    have pass := group_advances_schedule g m block frame.live inv aligned keys words
    simp only [roundsInstructions, dif_pos (show n < 16 by omega), List.foldl_append]
    exact ⟨frame.trans stage, pass, eq1, eq2⟩

def saveWorking : List X86.Instr :=
  [⟨.vmov .dqa .x9 .x1, 5⟩, ⟨.vmov .dqa .x10 .x2, 5⟩]

def feedForward : List X86.Instr :=
  [⟨.vbin .addd .x1 .x9, 5⟩, ⟨.vbin .addd .x2 .x10, 5⟩]

def compressionInstructions : List X86.Instr :=
  saveWorking ++ roundsInstructions 16 ++ feedForward

def compressionOffsets : List Nat := [0xda, 0xdf] ++ roundsOffsets 16 ++ [0x366, 0x36b]

def straightOffsets : Nat → List X86.Instr → List Nat
  | _, [] => []
  | off, i :: rest => off :: straightOffsets (off + i.len) rest

theorem compression_decodes :
    (compressionOffsets.mapM (decodeAt image)) = some compressionInstructions ∧
    compressionOffsets = straightOffsets 0xda compressionInstructions ∧
    0xda + (compressionInstructions.map X86.Instr.len).sum = 0x370 := by
  decide +kernel

private theorem mov5 (s : X86.Cpu) (d r : X86.XmmReg) (live : s.stopped = false) :
    X86.step ⟨.vmov .dqa d r, 5⟩ s = (s.setXmm d (s.getXmm r)).advance 5 := by
  unfold X86.step
  rw [live]
  rfl

private theorem paddd5 (s : X86.Cpu) (d r : X86.XmmReg) (live : s.stopped = false) :
    X86.step ⟨.vbin .addd d r, 5⟩ s =
      (s.setXmm d (X86.vbinApply .addd (s.getXmm d) (s.getXmm r))).advance 5 := by
  unfold X86.step
  rw [live]
  change (s.withSimd 0 (fun s => (s.setXmm d (X86.vbinApply .addd
    (s.getXmm d) (s.getXmm r))).advance 5)) = _
  exact X86.Cpu.withSimd_zero s _

private def addStates (left right : Spec.State) : Spec.State :=
  ⟨left.a + right.a, left.b + right.b, left.c + right.c, left.d + right.d,
   left.e + right.e, left.f + right.f, left.g + right.g, left.h + right.h⟩

private theorem feed_forward_execute (last : X86.Cpu) (work initial : Spec.State) (live : last.stopped = false)
    (ab : last.getXmm .x1 = abef work)
    (cd : last.getXmm .x2 = cdgh work)
    (s9 : last.getXmm .x9 = abef initial) (s10 : last.getXmm .x10 = cdgh initial) :
    let out := feedForward.foldl (fun cpu instr => X86.step instr cpu) last
    out.stopped = false ∧ out.regs = last.regs ∧ out.mem = last.mem ∧
      out.getXmm .x8 = last.getXmm .x8 ∧
      out.getXmm .x1 = abef (addStates work initial) ∧
      out.getXmm .x2 = cdgh (addStates work initial) := by
  simp only [feedForward, List.foldl_cons, List.foldl_nil, paddd5 last .x1 .x9 live]
  rw [paddd5 _ .x2 .x10 (by exact live)]
  refine ⟨live, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [xmm_after_advance, xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x1 ≠ .x8),
      xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x2 ≠ .x8)]
  · simp only [xmm_after_advance, xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x2 ≠ .x1),
      X86.Cpu.getXmm_setXmm_same, ab, s9, abef, paddd_pack, addStates]
  · simp only [xmm_after_advance, xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x1 ≠ .x2),
      xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x1 ≠ .x10), X86.Cpu.getXmm_setXmm_same,
      cd, s10, cdgh, paddd_pack, addStates]

/-- All contiguous SHA-NI block instructions from the two working-state
saves through feed-forward compute the pinned EthLib compression. -/
theorem compression_execute (s : X86.Cpu) (block : Vector (BitVec 32) 16) (initial : Spec.State)
    (running : s.stopped = false) (loaded : FetchedWords s block)
    (first : s.getXmm .x1 = abef initial) (second : s.getXmm .x2 = cdgh initial) :
    let out := compressionInstructions.foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧
      out.getXmm .x8 = s.getXmm .x8 ∧
      out.getXmm .x1 = abef (Spec.compression block initial) ∧
      out.getXmm .x2 = cdgh (Spec.compression block initial) := by
  let saved := (((s.setXmm .x9 (s.getXmm .x1)).advance 5).setXmm .x10 (s.getXmm .x2)).advance 5
  have saveRan : saveWorking.foldl (fun cpu instr => X86.step instr cpu) s = saved := by
    simp only [saveWorking, List.foldl_cons, List.foldl_nil, mov5 _ _ _ running]
    rw [mov5 _ _ _ (by exact running), xmm_after_advance,
      xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x9 ≠ .x2)]
  have keep (r : X86.XmmReg) (no9 : r ≠ .x9) (no10 : r ≠ .x10) : saved.getXmm r = s.getXmm r := by
    simp only [saved, xmm_after_advance, xmm_write_other _ _ _ _ no10.symm,
      xmm_write_other _ _ _ _ no9.symm]
  have save1 : saved.getXmm .x9 = abef initial := by
    simp only [saved, xmm_after_advance, xmm_write_other _ _ _ _ (by decide : X86.XmmReg.x10 ≠ .x9),
      X86.Cpu.getXmm_setXmm_same, first]
  have save2 : saved.getXmm .x10 = cdgh initial := by
    simp only [saved, xmm_after_advance, X86.Cpu.getXmm_setXmm_same, second]
  have mask : saved.getXmm .x8 = s.getXmm .x8 := keep _ (by decide) (by decide)
  have savedWords : FetchedWords saved block := by
    intro g
    change _ ∧ _ ∧ (g.val < 4 → X86.vshufbApply
      (s.readMem128 (s.regs.get .rdx + BitVec.ofNat 64 (16 * g.val))) (saved.getXmm .x8) = _)
    rw [mask]
    exact loaded g
  obtain ⟨lastFrame, _, ab, cd⟩ := rounds_execute saved block initial running savedWords
    ((keep _ (by decide) (by decide)).trans first) ((keep _ (by decide) (by decide)).trans second) 16 (by decide)
  rw [compressionInstructions, List.foldl_append, List.foldl_append, saveRan]
  let last := (roundsInstructions 16).foldl (fun cpu instr => X86.step instr cpu) saved
  have live : last.stopped = false := lastFrame.live
  have s9 : last.getXmm .x9 = abef initial := lastFrame.savedABEF.trans save1
  have s10 : last.getXmm .x10 = cdgh initial := lastFrame.savedCDGH.trans save2
  obtain ⟨done, regs, mem, sameMask, out1, out2⟩ := feed_forward_execute last (Spec.rounds block initial 64) initial live ab cd s9 s10
  exact ⟨done, regs.trans lastFrame.regs, mem.trans lastFrame.mem,
    sameMask.trans (lastFrame.mask.trans mask), out1, out2⟩

end Crypto.X86_64.SHA
