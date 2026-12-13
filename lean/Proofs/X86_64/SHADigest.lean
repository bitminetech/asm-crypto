import Proofs.X86_64.SHAReference
import Proofs.X86_64.SHAOperandTrace

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.ChaCha20

private theorem unpackLow (a b c d e f g h : BitVec 32) :
    X86.vbinApply .unpcklq (shaPack d c b a) (shaPack h g f e) = shaPack f e b a := by
  change 0#128 ||| (((shaPack d c b a).extractLsb' 0 64).setWidth 128 <<< 0) |||
    (((shaPack h g f e).extractLsb' 0 64).setWidth 128 <<< 64) = _
  unfold shaPack
  bv_kernel

private theorem unpackHigh (a b c d e f g h : BitVec 32) :
    X86.vbinApply .unpckhq (shaPack d c b a) (shaPack h g f e) = shaPack h g d c := by
  change 0#128 ||| (((shaPack d c b a).extractLsb' 64 64).setWidth 128 <<< 0) |||
    (((shaPack h g f e).extractLsb' 64 64).setWidth 128 <<< 64) = _
  unfold shaPack
  bv_kernel

private theorem shuffleB1 (a b c d : BitVec 32) :
    X86.vshufApply .d (shaPack d c b a) 0xb1 = shaPack c d a b := by
  let src := shaPack d c b a
  change 0#128 ||| ((shaD src 1).setWidth 128 <<< 0) |||
    ((shaD src 0).setWidth 128 <<< 32) ||| ((shaD src 3).setWidth 128 <<< 64) |||
    ((shaD src 2).setWidth 128 <<< 96) = _
  rcases lanes d c b a with ⟨p0,p1,p2,p3⟩
  simp only [src, p0, p1, p2, p3]
  unfold shaPack
  bv_kernel

private theorem shuffle1B (a b c d : BitVec 32) :
    X86.vshufApply .d (shaPack d c b a) 0x1b = shaPack a b c d := by
  let src := shaPack d c b a
  change 0#128 ||| ((shaD src 3).setWidth 128 <<< 0) |||
    ((shaD src 2).setWidth 128 <<< 32) ||| ((shaD src 1).setWidth 128 <<< 64) |||
    ((shaD src 0).setWidth 128 <<< 96) = _
  rcases lanes d c b a with ⟨p0,p1,p2,p3⟩
  simp only [src, p0, p1, p2, p3]
  unfold shaPack
  bv_kernel

def digestHalf (a b c d : BitVec 32) : BitVec 128 :=
  X86.vshufbApply (shaPack d c b a) shuffleMask

def digestInterleave : List Instr :=
  [⟨.vmov .dqa .x7 .x1, 4⟩,
   ⟨.vbin .unpcklq .x1 .x2, 4⟩, ⟨.vbin .unpckhq .x2 .x7, 4⟩,
   ⟨.vshuf .d .x1 .x1 0xb1, 5⟩, ⟨.vshuf .d .x2 .x2 0x1b, 5⟩,
   ⟨.vshufb .x2 .x8, 6⟩, ⟨.vshufb .x1 .x8, 6⟩]

theorem digest_interleave_decodes :
    ([0x38f, 0x393, 0x397, 0x39b, 0x3a0, 0x3a5, 0x3ab] : List Nat).mapM (decodeAt image) =
      some digestInterleave := by decide +kernel

theorem unpacks4 (s : Cpu) (d r : XmmReg) (high : Bool) (live : s.stopped = false) :
    let kind := if high then VBinKind.unpckhq else .unpcklq
    X86.step ⟨.vbin kind d r, 4⟩ s =
      (s.setXmm d (X86.vbinApply kind (s.getXmm d) (s.getXmm r))).advance 4 := by
  cases high <;> unfold X86.step <;> rw [live]
  all_goals
    change (s.withSimd 0#32 (fun cpu => (cpu.setXmm d
      (X86.vbinApply _ (cpu.getXmm d) (cpu.getXmm r))).advance 4)) = _
    exact X86.Cpu.withSimd_zero s _

theorem shuf5 (s : Cpu) (d r : XmmReg) (imm : BitVec 8) (live : s.stopped = false) :
    X86.step ⟨.vshuf .d d r imm, 5⟩ s = (s.setXmm d (X86.vshufApply .d (s.getXmm r) imm)).advance 5 := by
  unfold X86.step
  rw [live]
  rfl

private theorem shufb6 (s : Cpu) (d r : XmmReg) (live : s.stopped = false) :
    X86.step ⟨.vshufb d r, 6⟩ s = (s.setXmm d (X86.vshufbApply (s.getXmm d) (s.getXmm r))).advance 6 := by
  unfold X86.step
  rw [live]
  rfl

/-- The actual serialization operations put the first four digest words in
XMM2 and the second four in XMM1, with the big-endian byte order for storage. -/
theorem digest_interleave (s : Cpu) (h : Spec.State)
    (live : s.stopped = false) (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef h) (second : s.getXmm .x2 = cdgh h) :
    let out := digestInterleave.foldl (fun cpu instr => X86.step instr cpu) s
    out.stopped = false ∧ out.mem = s.mem ∧ out.regs = s.regs ∧
    out.getXmm .x2 = digestHalf h.a h.b h.c h.d ∧ out.getXmm .x1 = digestHalf h.e h.f h.g h.h := by
  have lo (cpu : Cpu) (r d : XmmReg) (ok : cpu.stopped = false) :
      X86.step ⟨.vbin .unpcklq d r, 4⟩ cpu =
        (cpu.setXmm d (vbinApply .unpcklq (cpu.getXmm d) (cpu.getXmm r))).advance 4 :=
    unpacks4 cpu d r false ok
  have hi (cpu : Cpu) (r d : XmmReg) (ok : cpu.stopped = false) :
      X86.step ⟨.vbin .unpckhq d r, 4⟩ cpu =
        (cpu.setXmm d (vbinApply .unpckhq (cpu.getXmm d) (cpu.getXmm r))).advance 4 :=
    unpacks4 cpu d r true ok
  simp only [digestInterleave, List.foldl_cons, List.foldl_nil, mov_register_step, lo, hi, shuf5, shufb6,
    live_write_advance, live, Cpu.advance_mem, Cpu.setXmm_mem, Cpu.advance_regs, Cpu.setXmm_regs,
    xmm_after_advance, Cpu.getXmm_setXmm_same,
    xmm_write_other _ _ _ _ (by decide : XmmReg.x7 ≠ .x1),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x7 ≠ .x2),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x1 ≠ .x2),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x1 ≠ .x7),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x2 ≠ .x1),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x7 ≠ .x8),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x1 ≠ .x8),
    xmm_write_other _ _ _ _ (by decide : XmmReg.x2 ≠ .x8),
    first, second, mask, abef, cdgh, unpackLow, unpackHigh, shuffleB1, shuffle1B, digestHalf, and_true]

theorem digest_interleave_loaded (base : Val) (s : Cpu) (h : Spec.State)
    (loaded : ImageLoaded base s) (live : s.stopped = false) (rip : s.rip = base + 0x38f)
    (aligned : (s.regs.get .rax).toNat % 16 = 0)
    (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef h) (second : s.getXmm .x2 = cdgh h) :
    ∃ out, LoadedSteps base digestInterleave s out ∧ out.rip = base + 0x3b1 ∧
      out.stopped = false ∧ out.mem = s.mem ∧ out.regs = s.regs ∧
      out.getXmm .x2 = digestHalf h.a h.b h.c h.d ∧ out.getXmm .x1 = digestHalf h.e h.f h.g h.h := by
  have positive : ∀ i ∈ digestInterleave, 0 < i.len := by
    intro i member
    exact of_decide_eq_true (List.all_eq_true.mp
      (show digestInterleave.all (fun i => decide (0 < i.len)) = true by decide +kernel) i member)
  have executable : (straightOffsets 0x38f digestInterleave).mapM (decodeAt image) = some digestInterleave := by
    rw [show straightOffsets 0x38f digestInterleave = [0x38f, 0x393, 0x397, 0x39b, 0x3a0, 0x3a5, 0x3ab] by decide +kernel]
    exact digest_interleave_decodes
  obtain ⟨exec, endPC⟩ := runLoaded base digestInterleave 0x38f s loaded live aligned rip
    (by decide +kernel) positive (by decide +kernel) executable
  exact ⟨_, exec, endPC, digest_interleave s h live mask first second⟩


theorem digest_interleave_trace_eq {base s t out other left right}
    (l : ObservedSteps base digestInterleave s out left)
    (r : ObservedSteps base digestInterleave t other right)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    left = right := by
  refine (l.straight_trace_eq r ?_ pc sp).1
  intro i member v live
  simp only [digestInterleave,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mov_register_step _ _ _ live]; exact ⟨rfl,rfl,rfl⟩
  · rw [show X86.step ⟨.vbin .unpcklq .x1 .x2, 4⟩ v = _ from unpacks4 v .x1 .x2 false live]
    exact ⟨rfl,rfl,rfl⟩
  · rw [show X86.step ⟨.vbin .unpckhq .x2 .x7, 4⟩ v = _ from unpacks4 v .x2 .x7 true live]
    exact ⟨rfl,rfl,rfl⟩
  · rw [shuf5 _ _ _ _ live]; exact ⟨rfl,rfl,rfl⟩
  · rw [shuf5 _ _ _ _ live]; exact ⟨rfl,rfl,rfl⟩
  · rw [shufb6 _ _ _ live]; exact ⟨rfl,rfl,rfl⟩
  · rw [shufb6 _ _ _ live]; exact ⟨rfl,rfl,rfl⟩

end Crypto.X86_64.SHA
