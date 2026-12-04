import Proofs.KzgFrMul.X86SignedLow
import Proofs.KzgFrMul.X86ProductChain
import Proofs.KzgFrMul.Correction

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word addWord)

def constantWord (s : Cpu) (base : Word) (off : Nat) : Word :=
  s.mem.readSize .q (base + BitVec.ofNat 64 (x86ModulusOffset + off))

structure CorrectionLimbFrame (s out : Cpu) (dst : GPR) (value : Word × Word) (length : Nat) : Prop where
  limb : out.regs.get dst = value.1
  carry : out.regs.get .rbp = value.2
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + BitVec.ofNat 64 length
  kept : ∀ r ∉ writesLimb dst, out.regs.get r = s.regs.get r

private theorem keeps_on_load {s loaded : Cpu} {r : GPR} {value : Word} (layout : loaded.regs = s.regs.set .rax value)
    (kept : r ≠ .rax) : loaded.regs.get r = s.regs.get r := by
  rw [layout, Regs.get_set_ne _ _ _ _ (Ne.symm kept)]

private theorem outside_rax (r dst : GPR) (outside : r ∉ writesLimb dst) : r ≠ .rax := by
  intro e
  subst r
  exact outside (by simp [writesLimb])

set_option maxRecDepth 10000 in
theorem correction_first_effect (s : Cpu) (start : Nat) (base : Word) (live : s.ms = none)
    (location : s.rip + 7#64 = base + BitVec.ofNat 64 (start + 18)) (fits : start + 18 ≤ x86ModulusOffset) :
    let word := constantWord s base 0
    let out := execute (readPool start 18 0 :: firstLimb) s
    CorrectionLimbFrame s out .r8 (multiplyAccumulate word (s.regs.get .rcx) 0#64 (s.regs.get .r8)) 20 := by
  let loaded := X86.step (readPool start 18 0) s
  obtain ⟨regs, pc, mem, liveLoaded⟩ := read_pool_effect s start 18 0 base live location (by simpa using fits)
  have layout : loaded.regs = s.regs.set .rax (constantWord s base 0) := regs
  obtain ⟨value, carry, _, memory, done⟩ := first_limb_effect loaded liveLoaded
  have a : loaded.regs.get .rax = constantWord s base 0 := by rw [layout, Regs.get_set_same]
  rw [a, keeps_on_load layout (by decide : GPR.rcx ≠ .rax), keeps_on_load layout (by decide : GPR.r8 ≠ .rax)] at value carry
  have nextPc := first_pc loaded liveLoaded
  change loaded.rip = s.rip + 7#64 at pc
  rw [pc, BitVec.add_assoc] at nextPc
  refine ⟨value, carry, memory.trans mem, done, nextPc, ?_⟩
  intro r kept
  exact (first_preserved loaded liveLoaded r kept).trans (keeps_on_load layout (outside_rax r .r8 kept))

set_option maxRecDepth 10000 in
theorem correction_middle_effect (s : Cpu) (start offPc offPool : Nat) (base : Word) (dst src : GPR)
    (live : s.ms = none) (known : (dst, src) ∈ ([(.r8, .r9), (.r9, .r10), (.r10, .r11)] : List (GPR × GPR)))
    (location : s.rip + 7#64 = base + BitVec.ofNat 64 (start + offPc))
    (fits : start + offPc ≤ x86ModulusOffset + offPool) :
    let word := constantWord s base offPool
    let out := execute (readPool start offPc offPool :: correctionLimb src dst) s
    CorrectionLimbFrame s out dst (multiplyAccumulate word (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get src)) 30 := by
  let loaded := X86.step (readPool start offPc offPool) s
  obtain ⟨regs, pc, mem, liveLoaded⟩ := read_pool_effect s start offPc offPool base live location fits
  have layout : loaded.regs = s.regs.set .rax (constantWord s base offPool) := regs
  obtain ⟨value, carry, _, memory, done⟩ := correction_limb_effect loaded liveLoaded dst src known
  obtain ⟨nextPC, saved⟩ := correction_limb_frame loaded liveLoaded dst src known
  have a : loaded.regs.get .rax = constantWord s base offPool := by rw [layout, Regs.get_set_same]
  have source : src ≠ .rax := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at known
    rcases known with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  rw [a, keeps_on_load layout (by decide : GPR.rcx ≠ .rax), keeps_on_load layout (by decide : GPR.rbp ≠ .rax),
    keeps_on_load layout source] at value carry
  change loaded.rip = s.rip + 7#64 at pc
  rw [pc, BitVec.add_assoc] at nextPC
  refine ⟨value, carry, memory.trans mem, done, nextPC, ?_⟩
  intro r kept
  exact (saved r kept).trans (keeps_on_load layout (outside_rax r dst kept))

structure LastCorrectionFrame (s out : Cpu) (result : Word × Word) : Prop where
  low : out.regs.get .r10 = result.1
  high : out.regs.get .r11 = (addWord (s.regs.get .r12) result.2 false).1
  top : out.regs.get .r12 = (addWord (s.regs.get .r13) 0#64 (addWord (s.regs.get .r12) result.2 false).2).1
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + 40#64
  kept : ∀ r ∉ lastCorrectionClobbers, out.regs.get r = s.regs.get r

theorem correction_last_effect (s : Cpu) (base : Word) (start : Nat) (live : s.ms = none)
    (location : s.rip + 7#64 = base + BitVec.ofNat 64 (start + 98))
    (fits : start + 98 ≤ x86ModulusOffset + 24) :
    let out := execute (readPool start 98 24 :: correctionLast) s
    let result := multiplyAccumulate (constantWord s base 24) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r11)
    LastCorrectionFrame s out result := by
  let loaded := X86.step (readPool start 98 24) s
  obtain ⟨regs, loc, mem, liveLoaded⟩ := read_pool_effect s start 98 24 base live location fits
  have layout : loaded.regs = s.regs.set .rax (constantWord s base 24) := regs
  have first : loaded.regs.get .rax = constantWord s base 24 := by rw [layout, Regs.get_set_same]
  obtain ⟨low, high, top, memory, lastLive⟩ := last_correction_effect loaded liveLoaded
  have kept (r : GPR) (different : r ≠ .rax) : loaded.regs.get r = s.regs.get r := keeps_on_load layout different
  rw [first, kept .rcx (by decide), kept .rbp (by decide), kept .r11 (by decide)] at low high top
  rw [kept .r12 (by decide)] at high top
  rw [kept .r13 (by decide)] at top
  obtain ⟨pc, saved⟩ := correction_last_frame loaded liveLoaded
  change loaded.rip = s.rip + 7#64 at loc
  rw [loc, BitVec.add_assoc] at pc
  refine ⟨low, high, top, memory.trans mem, lastLive, pc, ?_⟩
  intro r outside
  have notLoad : r ≠ .rax := by
    intro same
    subst r
    exact outside (by simp [lastCorrectionClobbers])
  exact (saved r outside).trans (kept r notLoad)

def correctionConstants (s : Cpu) (base : Word) : List Word :=
  [constantWord s base 0, constantWord s base 8, constantWord s base 16, constantWord s base 24]

def lowWords (s : Cpu) : List Word := [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11]

private theorem execute_append (first rest : List Instr) (s : Cpu) :
    execute (first ++ rest) s = execute rest (execute first s) := by
  simp only [execute, List.foldl_append]

private theorem position (s : Cpu) (base : Word) (start atNext : Nat)
    (here : s.rip = base + BitVec.ofNat 64 (start + atNext)) :
    s.rip + 7#64 = base + BitVec.ofNat 64 (start + (atNext + 7)) := by
  rw [here, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

structure CorrectionFrame (s out : Cpu) (base : Word) (start : Nat) : Prop where
  limbs : limbWords out = correctionLimbs (correctionConstants s base) (lowWords s)
    (s.regs.get .r8 * constantWord s base 32) (s.regs.get .r12) (s.regs.get .r13)
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = base + BitVec.ofNat 64 (start + 131)
  kept : BodyFrame s out

private theorem output_words (m0 m1 m2 m3 a0 a1 a2 a3 factor fifth sixth : Word) :
    let w0 := multiplyAccumulate m0 factor 0#64 a0
    let w1 := multiplyAccumulate m1 factor w0.2 a1
    let w2 := multiplyAccumulate m2 factor w1.2 a2
    let w3 := multiplyAccumulate m3 factor w2.2 a3
    let high := addWord fifth w3.2 false
    let extra := addWord sixth 0#64 high.2
    [w1.1, w2.1, w3.1, high.1, extra.1] =
      correctionLimbs [m0, m1, m2, m3] [a0, a1, a2, a3] factor fifth sixth := rfl

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem correction_effect (s : Cpu) (base : Word) (start : Nat) (live : s.ms = none)
    (here : s.rip = base + BitVec.ofNat 64 start) (fits : start + 98 ≤ x86ModulusOffset) :
    CorrectionFrame s (execute (correctionCode start) s) base start := by
  let factor := s.regs.get .r8 * constantWord s base 32
  let factored := execute (correctionFactor start) s
  let first := execute (readPool start 18 0 :: firstLimb) factored
  let second := execute (readPool start 38 8 :: correctionLimb .r9 .r8) first
  let third := execute (readPool start 68 16 :: correctionLimb .r10 .r9) second
  let final := execute (readPool start 98 24 :: correctionLast) third
  obtain ⟨factorRegs, pc0, memory0, live0⟩ := factor_effect s start base live here (by omega)
  have factoredRegs : factored.regs = s.regs.set .rcx factor := factorRegs
  have factoredMemory : factored.mem = s.mem := memory0
  have factor0 : factored.regs.get .rcx = factor := by rw [factoredRegs, Regs.get_set_same]
  have keep0 (r : GPR) (h : r ≠ .rcx) : factored.regs.get r = s.regs.get r := by
    rw [factoredRegs, Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  have frame0 := correction_first_effect factored start base live0 (position factored base start 11 pc0) (by omega)
  have pc1 : first.rip = base + BitVec.ofNat 64 (start + 31) := by
    rw [frame0.pc, pc0, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have frame1 := correction_middle_effect first start 38 8 base .r8 .r9 frame0.live (by simp [writesLimb, lastCorrectionClobbers])
    (position first base start 31 pc1) (by omega)
  have pc2 : second.rip = base + BitVec.ofNat 64 (start + 61) := by
    rw [frame1.pc, pc1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have frame2 := correction_middle_effect second start 68 16 base .r9 .r10 frame1.live (by simp [writesLimb, lastCorrectionClobbers])
    (position second base start 61 pc2) (by omega)
  have pc3 : third.rip = base + BitVec.ofNat 64 (start + 91) := by
    rw [frame2.pc, pc2, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have frame3 := correction_last_effect third base start frame2.live (position third base start 91 pc3) (by omega)
  have pc4 : final.rip = base + BitVec.ofNat 64 (start + 131) := by
    rw [frame3.pc, pc3, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have memory1 : first.mem = s.mem := frame0.memory.trans memory0
  have memory2 : second.mem = s.mem := frame1.memory.trans memory1
  have memory3 : third.mem = s.mem := frame2.memory.trans memory2
  have saved1 (r : GPR) (outside : r ∉ writesLimb .r8) : first.regs.get r = factored.regs.get r := frame0.kept r outside
  have saved2 (r : GPR) (outside : r ∉ writesLimb .r8) : second.regs.get r = factored.regs.get r :=
    (frame1.kept r outside).trans (saved1 r outside)
  have saved3 (r : GPR) (a : r ∉ writesLimb .r8) (b : r ∉ writesLimb .r9) : third.regs.get r = factored.regs.get r :=
    (frame2.kept r b).trans (saved2 r a)
  have fixed (r : GPR) (allowed : r ∈ fixedRegisters) : final.regs.get r = s.regs.get r := by
    simp only [fixedRegisters, List.mem_cons, List.not_mem_nil, or_false] at allowed
    rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (frame3.kept _ (by simp [writesLimb, lastCorrectionClobbers])).trans ((saved3 _ (by simp [writesLimb, lastCorrectionClobbers]) (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 _ (by simp [writesLimb, lastCorrectionClobbers])))
  let a0 := multiplyAccumulate (constantWord s base 0) factor 0#64 (s.regs.get .r8)
  let a1 := multiplyAccumulate (constantWord s base 8) factor a0.2 (s.regs.get .r9)
  let a2 := multiplyAccumulate (constantWord s base 16) factor a1.2 (s.regs.get .r10)
  let a3 := multiplyAccumulate (constantWord s base 24) factor a2.2 (s.regs.get .r11)
  have value0 : multiplyAccumulate (constantWord factored base 0) (factored.regs.get .rcx) 0#64
      (factored.regs.get .r8) = a0 := by
    rw [factor0, keep0 .r8 (by simp [writesLimb, lastCorrectionClobbers])]
    simp only [constantWord, factoredMemory, a0]
  have carry0 := frame0.carry.trans (congrArg Prod.snd value0)
  have value1 : multiplyAccumulate (constantWord first base 8) (first.regs.get .rcx) (first.regs.get .rbp)
      (first.regs.get .r9) = a1 := by
    rw [saved1 .rcx (by simp [writesLimb, lastCorrectionClobbers]), factor0, carry0, saved1 .r9 (by simp [writesLimb, lastCorrectionClobbers]), keep0 .r9 (by simp [writesLimb, lastCorrectionClobbers])]
    simp only [constantWord, memory1, a1]
  have carry1 := frame1.carry.trans (congrArg Prod.snd value1)
  have value2 : multiplyAccumulate (constantWord second base 16) (second.regs.get .rcx) (second.regs.get .rbp)
      (second.regs.get .r10) = a2 := by
    rw [saved2 .rcx (by simp [writesLimb, lastCorrectionClobbers]), factor0, carry1, saved2 .r10 (by simp [writesLimb, lastCorrectionClobbers]), keep0 .r10 (by simp [writesLimb, lastCorrectionClobbers])]
    simp only [constantWord, memory2, a2]
  have carry2 := frame2.carry.trans (congrArg Prod.snd value2)
  have value3 : multiplyAccumulate (constantWord third base 24) (third.regs.get .rcx) (third.regs.get .rbp)
      (third.regs.get .r11) = a3 := by
    rw [saved3 .rcx (by simp [writesLimb, lastCorrectionClobbers]) (by simp [writesLimb, lastCorrectionClobbers]), factor0, carry2, saved3 .r11 (by simp [writesLimb, lastCorrectionClobbers]) (by simp [writesLimb, lastCorrectionClobbers]), keep0 .r11 (by simp [writesLimb, lastCorrectionClobbers])]
    simp only [constantWord, memory3, a3]
  have low0 : final.regs.get .r8 = a1.1 :=
    (frame3.kept .r8 (by simp [writesLimb, lastCorrectionClobbers])).trans ((frame2.kept .r8 (by simp [writesLimb, lastCorrectionClobbers])).trans (frame1.limb.trans (congrArg Prod.fst value1)))
  have low1 : final.regs.get .r9 = a2.1 :=
    (frame3.kept .r9 (by simp [writesLimb, lastCorrectionClobbers])).trans (frame2.limb.trans (congrArg Prod.fst value2))
  have low2 : final.regs.get .r10 = a3.1 := frame3.low.trans (congrArg Prod.fst value3)
  have high := frame3.high
  have top := frame3.top
  have savedFifth : third.regs.get .r12 = s.regs.get .r12 :=
    (saved3 .r12 (by simp [writesLimb, lastCorrectionClobbers]) (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r12 (by simp [writesLimb, lastCorrectionClobbers]))
  have savedSixth : third.regs.get .r13 = s.regs.get .r13 :=
    (saved3 .r13 (by simp [writesLimb, lastCorrectionClobbers]) (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r13 (by simp [writesLimb, lastCorrectionClobbers]))
  rw [value3, savedFifth] at high top
  rw [savedSixth] at top
  have upper : final.regs.get .r11 = (addWord (s.regs.get .r12) a3.2 false).1 := high
  have extra : final.regs.get .r12 = (addWord (s.regs.get .r13) 0#64 (addWord (s.regs.get .r12) a3.2 false).2).1 := top
  have run : execute (correctionCode start) s = final := by
    have segments : correctionCode start = correctionFactor start ++ (readPool start 18 0 :: firstLimb) ++
        (readPool start 38 8 :: correctionLimb .r9 .r8) ++ (readPool start 68 16 :: correctionLimb .r10 .r9) ++
        (readPool start 98 24 :: correctionLast) := by
      simp only [correctionCode, List.append_assoc, List.cons_append, List.nil_append]
    rw [segments]
    simp only [execute_append, final, third, second, first, factored]
  rw [run]
  refine ⟨?_, frame3.memory.trans memory3, frame3.live, pc4, fixed⟩
  simp only [limbWords, List.map_cons, List.map_nil, low0, low1, low2, upper, extra, correctionConstants, lowWords]
  exact output_words ..

end Crypto.Kzg.FrMul.X86_64
