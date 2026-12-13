import Proofs.X86_64.SHABlockBytes

namespace Crypto.X86_64.SHA

open EthLib.Cryptography.Hash.Sha256

def blockOp (op : X86.Op) : Bool :=
  match op with
  | .vload .dqu _ ea => !ea.lock
  | .vload .dqa _ ⟨some .rax, none, _, disp, false, none, false, _⟩ => disp.toNat % 16 == 0
  | .vmov .. | .vshufb .. | .vshuf .. | .valignr .. | .vsha ..
  | .vbin .addd .. | .vbin .unpckhq .. | .vbin .unpcklq .. => true
  | _ => false

private theorem block_op_allowed :
    compressionInstructions.all (fun i => blockOp i.op) = true := by decide +kernel

private theorem alignedSum (a b : X86.Val) (al : a.toNat % 16 = 0)
    (bl : b.toNat % 16 = 0) : X86.aligned16 (a + b) = true := by
  unfold X86.aligned16
  apply beq_iff_eq.2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (a + b).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  omega

private theorem block_op_step (op : X86.Op) (n : Nat) (s : X86.Cpu) (live : s.stopped = false)
    (aligned : (s.regs.get .rax).toNat % 16 = 0) (allowed : blockOp op = true) :
    let t := X86.step ⟨op,n⟩ s
    t.stopped = false ∧ t.regs = s.regs ∧ t.mem = s.mem ∧
      t.rip = s.rip + BitVec.ofNat 64 n := by
  cases op <;> try (simp only [blockOp, Bool.false_eq_true] at allowed)
  case vload kind dst ea =>
    cases kind <;> try (simp only [Bool.false_eq_true] at allowed)
    case dqu =>
      have locked : ea.lock = false := by simpa [blockOp] using allowed
      unfold X86.step
      rw [live]
      have legal : (X86.Op.vload .dqu dst ea).lockIllegal = false := by
        simp [X86.Op.lockIllegal, X86.Op.anyLocked, locked]
      rw [show (X86.Instr.mk (.vload .dqu dst ea) n).op.lockIllegal = false from legal]
      exact ⟨live, rfl, rfl, rfl⟩
    case dqa =>
      obtain ⟨base, index, scale, disp, rel, seg, lock, proof⟩ := ea
      cases base <;> cases index <;> cases rel <;> cases seg <;> cases lock <;>
        try (simp only [Bool.false_eq_true] at allowed)
      rename_i r
      cases r <;> try (simp only [Bool.false_eq_true] at allowed)
      have low : disp.toNat % 16 = 0 := by simpa [blockOp] using allowed
      unfold X86.step
      rw [live]
      have a := alignedSum (s.regs.get .rax) disp aligned low
      change (let t := if !X86.aligned16 (s.regs.get .rax + 0#64 + disp) then _
        else (s.setXmm dst (s.readMem128 (s.regs.get .rax + 0#64 + disp))).advance n
        t.stopped = false ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.rip = s.rip + BitVec.ofNat 64 n)
      rw [BitVec.add_zero, a]
      exact ⟨live, rfl, rfl, rfl⟩
  case vbin k dst src =>
    cases k <;> try (simp only [Bool.false_eq_true] at allowed)
    all_goals
      unfold X86.step
      rw [live]
      change (let t := (s.withSimd 0#32 fun cpu => (cpu.setXmm dst
        (X86.vbinApply _ (cpu.getXmm dst) (cpu.getXmm src))).advance n)
        t.stopped = false ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.rip = s.rip + BitVec.ofNat 64 n)
      rw [X86.Cpu.withSimd_zero]
      exact ⟨live, rfl, rfl, rfl⟩
  all_goals
    unfold X86.step
    rw [live]
    exact ⟨live, rfl, rfl, rfl⟩

theorem fetchedAt (base : X86.Val) (s : X86.Cpu) (off : Nat) (i : X86.Instr)
    (loaded : ImageLoaded base s) (rip : s.rip = base + BitVec.ofNat 64 off)
    (inside : off < functionBytes) (bound : off + i.len ≤ functionBytes)
    (decoded : decodeAt image off = some i) :
    fetch base s = some i := by
  have offset : (s.rip - base).toNat = off := by
    rw [rip, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact lt_trans inside (by decide +kernel)
  have bytes (j : Nat) (hj : j < i.len) :
      s.mem.read (s.rip + BitVec.ofNat 64 j) = image[off + j]!.toBitVec := by
    rw [rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loaded _ (by rw [size_image]; unfold functionBytes at bound; omega)
  unfold fetch
  simp [offset, inside, decoded, bound]
  simp only [guard, if_pos bytes, pure, Option.bind_some]

inductive LoadedSteps (base : X86.Val) : List X86.Instr → X86.Cpu → X86.Cpu → Prop where
  | nil (s : X86.Cpu) : LoadedSteps base [] s s
  | cons {i : X86.Instr} {rest : List X86.Instr} {s mid t : X86.Cpu} :
      fetch base s = some i → stepLoaded base s = some mid →
      LoadedSteps base rest mid t → LoadedSteps base (i :: rest) s t

theorem runLoaded (base : X86.Val) (code : List X86.Instr) (off : Nat) (s : X86.Cpu)
    (loaded : ImageLoaded base s) (running : s.stopped = false)
    (rAligned : (s.regs.get .rax).toNat % 16 = 0)
    (rip : s.rip = base + BitVec.ofNat 64 off)
    (safe : code.all (fun i => blockOp i.op) = true)
    (lengths : ∀ i ∈ code, 0 < i.len)
    (bound : off + (code.map X86.Instr.len).sum ≤ functionBytes)
    (decoded : (straightOffsets off code).mapM (decodeAt image) = some code) :
    let out := code.foldl (fun cpu i => X86.step i cpu) s
    LoadedSteps base code s out ∧ out.rip = base + BitVec.ofNat 64 (off + (code.map X86.Instr.len).sum) := by
  induction code generalizing off s with
  | nil =>
    exact ⟨LoadedSteps.nil _, by simpa using rip⟩
  | cons i rest ih =>
    have hlen : 0 < i.len := lengths _ (by simp)
    simp only [List.map_cons, List.sum_cons] at bound
    have within : off < functionBytes := by omega
    have limit : off + i.len ≤ functionBytes := by omega
    simp only [straightOffsets, List.mapM_cons] at decoded
    cases fetched : decodeAt image off <;> simp [fetched] at decoded
    rename_i decodedHead
    cases decodedTail : (straightOffsets (off + i.len) rest).mapM (decodeAt image) <;> simp [decodedTail] at decoded
    obtain ⟨head, tail⟩ := decoded
    subst decodedHead
    rw [tail] at decodedTail
    have fetched := fetchedAt base s off i loaded rip within limit fetched
    let mid := X86.step i s
    have performed : stepLoaded base s = some mid := by
      unfold stepLoaded
      simp [running, fetched, mid]
    have pcSafe : blockOp i.op = true ∧ rest.all (fun i => blockOp i.op) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using safe
    have frame := block_op_step i.op i.len s running rAligned pcSafe.1
    have imageMid : ImageLoaded base mid := by
      intro a ha
      rw [frame.2.2.1]
      exact loaded _ ha
    have ripMid : mid.rip = base + BitVec.ofNat 64 (off + i.len) := by
      rw [frame.2.2.2, rip, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨steps, endpoint⟩ := ih (off + i.len) mid imageMid frame.1
      (by rw [frame.2.1]; exact rAligned)
      ripMid pcSafe.2 (fun instr h => lengths instr (by simp [h])) (by omega) decodedTail
    refine ⟨.cons fetched performed steps, ?_⟩
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using endpoint

private theorem compression_positive :
    ∀ i ∈ compressionInstructions, 0 < i.len := by
  intro i member
  exact of_decide_eq_true (List.all_eq_true.mp
    (show compressionInstructions.all (fun i => decide (0 < i.len)) = true by decide +kernel) i member)

/-- The block's instructions are fetched from their original addresses and
execute to the pinned EthLib compression over the original memory bytes. -/
theorem compression_loaded (base : X86.Val) (s : X86.Cpu) (initial : Spec.State)
    (loaded : ImageLoaded base s) (running : s.stopped = false)
    (rip : s.rip = base + 0xda) (aligned : base.toNat % 16 = 0)
    (pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128))
    (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef initial) (second : s.getXmm .x2 = cdgh initial) :
    ∃ out, LoadedSteps base compressionInstructions s out ∧ out.rip = base + 0x370 ∧
      out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧
      out.getXmm .x8 = s.getXmm .x8 ∧
      out.getXmm .x1 = abef (Spec.compression (inputBlock s) initial) ∧
      out.getXmm .x2 = cdgh (Spec.compression (inputBlock s) initial) := by
  have addressAligned : (s.regs.get .rax).toNat % 16 = 0 := by
    rw [pool, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [constantsOffset, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
    omega
  have decode : (straightOffsets 0xda compressionInstructions).mapM (decodeAt image) = some compressionInstructions := by
    rw [← compression_decodes.2.1]
    exact compression_decodes.1
  have size := compression_decodes.2.2
  obtain ⟨steps, stop⟩ := runLoaded base compressionInstructions 0xda s loaded running addressAligned rip
    block_op_allowed compression_positive (by rw [size]; decide +kernel) decode
  rw [size] at stop
  have compression := compression_execute s (inputBlock s) initial running
    (fetched_words_of_image base s loaded aligned pool mask) first second
  exact ⟨_, steps, stop, compression⟩

end Crypto.X86_64.SHA
