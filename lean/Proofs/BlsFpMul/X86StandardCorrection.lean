import Proofs.BlsFpMul.X86StandardModulus

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word addWord)
open Crypto.Kzg.FrMul (multiplyAccumulate correctionLimbs)
open Crypto.Kzg.FrMul.X86_64 (correctionLimb firstLimb)

def constantWord (s : Cpu) (base : Word) (off : Nat) : Word :=
  s.mem.readSize .q (base + BitVec.ofNat 64 (Standard.x86ModulusOffset + off))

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
    (location : s.rip + 7#64 = base + BitVec.ofNat 64 (start + 18)) (fits : start + 18 ≤ Standard.x86ModulusOffset) :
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
    (live : s.ms = none) (known : (dst, src) ∈ ([(.r8, .r9), (.r9, .r10), (.r10, .r11), (.r11, .r12), (.r12, .r13)] : List (GPR × GPR)))
    (location : s.rip + 7#64 = base + BitVec.ofNat 64 (start + offPc))
    (fits : start + offPc ≤ Standard.x86ModulusOffset + offPool) :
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
    rcases known with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  rw [a, keeps_on_load layout (by decide : GPR.rcx ≠ .rax), keeps_on_load layout (by decide : GPR.rbp ≠ .rax),
    keeps_on_load layout source] at value carry
  change loaded.rip = s.rip + 7#64 at pc
  rw [pc, BitVec.add_assoc] at nextPC
  refine ⟨value, carry, memory.trans mem, done, nextPC, ?_⟩
  intro r kept
  exact (saved r kept).trans (keeps_on_load layout (outside_rax r dst kept))

structure LastCorrectionFrame (s out : Cpu) (result : Word × Word) : Prop where
  low : out.regs.get .r12 = result.1
  high : out.regs.get .r13 = (addWord (s.regs.get .r14) result.2 false).1
  top : out.regs.get .r14 = (addWord (s.regs.get .r15) 0#64 (addWord (s.regs.get .r14) result.2 false).2).1
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + 40#64
  kept : ∀ r ∉ lastCorrectionClobbers, out.regs.get r = s.regs.get r

theorem correction_last_effect (s : Cpu) (base : Word) (start : Nat) (live : s.ms = none)
    (location : s.rip + 7#64 = base + BitVec.ofNat 64 (start + 158))
    (fits : start + 158 ≤ Standard.x86ModulusOffset + 40) :
    let out := execute (readPool start 158 40 :: correctionLast) s
    let result := multiplyAccumulate (constantWord s base 40) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r13)
    LastCorrectionFrame s out result := by
  let loaded := X86.step (readPool start 158 40) s
  obtain ⟨regs, loc, mem, liveLoaded⟩ := read_pool_effect s start 158 40 base live location fits
  have layout : loaded.regs = s.regs.set .rax (constantWord s base 40) := regs
  have first : loaded.regs.get .rax = constantWord s base 40 := by rw [layout, Regs.get_set_same]
  obtain ⟨low, high, top, memory, lastLive⟩ := last_correction_effect loaded liveLoaded
  have kept (r : GPR) (different : r ≠ .rax) : loaded.regs.get r = s.regs.get r := keeps_on_load layout different
  rw [first, kept .rcx (by decide), kept .rbp (by decide), kept .r13 (by decide)] at low high top
  rw [kept .r14 (by decide)] at high top
  rw [kept .r15 (by decide)] at top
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
  [constantWord s base 0, constantWord s base 8, constantWord s base 16,
    constantWord s base 24, constantWord s base 32, constantWord s base 40]

def accumulatorWords (s : Cpu) : List Word := modulusRemainder s ++ [s.regs.get .r14]

private theorem position (s : Cpu) (base : Word) (start atNext : Nat)
    (here : s.rip = base + BitVec.ofNat 64 (start + atNext)) :
    s.rip + 7#64 = base + BitVec.ofNat 64 (start + (atNext + 7)) := by
  rw [here, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

structure CorrectionFrame (s out : Cpu) (base : Word) (start : Nat) : Prop where
  limbs : accumulatorWords out = correctionLimbs (correctionConstants s base) (modulusRemainder s)
    (s.regs.get .r8 * constantWord s base 48) (s.regs.get .r14) (s.regs.get .r15)
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = base + BitVec.ofNat 64 (start + 191)
  kept : BodyFrame s out

attribute [local irreducible] execute

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem correction_effect (s : Cpu) (base : Word) (start : Nat) (live : s.ms = none)
    (here : s.rip = base + BitVec.ofNat 64 start) (fits : start + 158 ≤ Standard.x86ModulusOffset) :
    CorrectionFrame s (execute (correction start) s) base start := by
  let mulFactor := s.regs.get .r8 * constantWord s base 48
  let st0 := execute (factor start) s
  obtain ⟨factorRegs, pc0, memory0, live0⟩ := factor_effect s start base live here (by omega)
  change st0.mem = s.mem at memory0
  have factor0 : st0.regs.get .rcx = mulFactor := by rw [factorRegs, Regs.get_set_same]; rfl
  have keep0 (r : GPR) (h : r ≠ .rcx) : st0.regs.get r = s.regs.get r := by
    rw [factorRegs, Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  let st1 := execute (readPool start 18 0 :: firstLimb) st0
  have h1 := correction_first_effect st0 start base live0 (position st0 base start 11 pc0) (by omega)
  have pc1 : st1.rip = base + BitVec.ofNat 64 (start + 31) := by
    rw [h1.pc, pc0, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have memory1 : st1.mem = s.mem := h1.memory.trans memory0
  let a1 := multiplyAccumulate (constantWord s base 0) mulFactor 0#64 (s.regs.get .r8)
  have reg1 : st0.regs.get .r8 = s.regs.get .r8 :=
    keep0 .r8 (by decide)
  have factor1 : st0.regs.get .rcx = mulFactor :=
    factor0
  have value1 : multiplyAccumulate (constantWord st0 base 0) (st0.regs.get .rcx) 0#64 (st0.regs.get .r8) = a1 := by
    rw [factor1, reg1]
    simp only [constantWord, memory0, a1]
  have carry1 : st1.regs.get .rbp = a1.2 := h1.carry.trans (congrArg Prod.snd value1)
  let st2 := execute (readPool start 38 8 :: correctionLimb .r9 .r8) st1
  have h2 := correction_middle_effect st1 start 38 8 base .r8 .r9 h1.live (by simp) (position st1 base start 31 pc1) (by omega)
  have pc2 : st2.rip = base + BitVec.ofNat 64 (start + 61) := by
    rw [h2.pc, pc1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have memory2 : st2.mem = s.mem := h2.memory.trans memory1
  let a2 := multiplyAccumulate (constantWord s base 8) mulFactor a1.2 (s.regs.get .r9)
  have reg2 : st1.regs.get .r9 = s.regs.get .r9 :=
    (h1.kept .r9 (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r9 (by decide))
  have factor2 : st1.regs.get .rcx = mulFactor :=
    (h1.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans (factor0)
  have value2 : multiplyAccumulate (constantWord st1 base 8) (st1.regs.get .rcx) (st1.regs.get .rbp) (st1.regs.get .r9) = a2 := by
    rw [factor2, reg2, carry1]
    simp only [constantWord, memory1, a2]
  have carry2 : st2.regs.get .rbp = a2.2 := h2.carry.trans (congrArg Prod.snd value2)
  have val2 : st2.regs.get .r8 = a2.1 := h2.limb.trans (congrArg Prod.fst value2)
  let st3 := execute (readPool start 68 16 :: correctionLimb .r10 .r9) st2
  have h3 := correction_middle_effect st2 start 68 16 base .r9 .r10 h2.live (by simp) (position st2 base start 61 pc2) (by omega)
  have pc3 : st3.rip = base + BitVec.ofNat 64 (start + 91) := by
    rw [h3.pc, pc2, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have memory3 : st3.mem = s.mem := h3.memory.trans memory2
  let a3 := multiplyAccumulate (constantWord s base 16) mulFactor a2.2 (s.regs.get .r10)
  have reg3 : st2.regs.get .r10 = s.regs.get .r10 :=
    (h2.kept .r10 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .r10 (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r10 (by decide)))
  have factor3 : st2.regs.get .rcx = mulFactor :=
    (h2.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans (factor0))
  have value3 : multiplyAccumulate (constantWord st2 base 16) (st2.regs.get .rcx) (st2.regs.get .rbp) (st2.regs.get .r10) = a3 := by
    rw [factor3, reg3, carry2]
    simp only [constantWord, memory2, a3]
  have carry3 : st3.regs.get .rbp = a3.2 := h3.carry.trans (congrArg Prod.snd value3)
  have val3 : st3.regs.get .r9 = a3.1 := h3.limb.trans (congrArg Prod.fst value3)
  let st4 := execute (readPool start 98 24 :: correctionLimb .r11 .r10) st3
  have h4 := correction_middle_effect st3 start 98 24 base .r10 .r11 h3.live (by simp) (position st3 base start 91 pc3) (by omega)
  have pc4 : st4.rip = base + BitVec.ofNat 64 (start + 121) := by
    rw [h4.pc, pc3, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have memory4 : st4.mem = s.mem := h4.memory.trans memory3
  let a4 := multiplyAccumulate (constantWord s base 24) mulFactor a3.2 (s.regs.get .r11)
  have reg4 : st3.regs.get .r11 = s.regs.get .r11 :=
    (h3.kept .r11 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .r11 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .r11 (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r11 (by decide))))
  have factor4 : st3.regs.get .rcx = mulFactor :=
    (h3.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans (factor0)))
  have value4 : multiplyAccumulate (constantWord st3 base 24) (st3.regs.get .rcx) (st3.regs.get .rbp) (st3.regs.get .r11) = a4 := by
    rw [factor4, reg4, carry3]
    simp only [constantWord, memory3, a4]
  have carry4 : st4.regs.get .rbp = a4.2 := h4.carry.trans (congrArg Prod.snd value4)
  have val4 : st4.regs.get .r10 = a4.1 := h4.limb.trans (congrArg Prod.fst value4)
  let st5 := execute (readPool start 128 32 :: correctionLimb .r12 .r11) st4
  have h5 := correction_middle_effect st4 start 128 32 base .r11 .r12 h4.live (by simp) (position st4 base start 121 pc4) (by omega)
  have pc5 : st5.rip = base + BitVec.ofNat 64 (start + 151) := by
    rw [h5.pc, pc4, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have memory5 : st5.mem = s.mem := h5.memory.trans memory4
  let a5 := multiplyAccumulate (constantWord s base 32) mulFactor a4.2 (s.regs.get .r12)
  have reg5 : st4.regs.get .r12 = s.regs.get .r12 :=
    (h4.kept .r12 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h3.kept .r12 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .r12 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .r12 (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r12 (by decide)))))
  have factor5 : st4.regs.get .rcx = mulFactor :=
    (h4.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h3.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans (factor0))))
  have value5 : multiplyAccumulate (constantWord st4 base 32) (st4.regs.get .rcx) (st4.regs.get .rbp) (st4.regs.get .r12) = a5 := by
    rw [factor5, reg5, carry4]
    simp only [constantWord, memory4, a5]
  have carry5 : st5.regs.get .rbp = a5.2 := h5.carry.trans (congrArg Prod.snd value5)
  have val5 : st5.regs.get .r11 = a5.1 := h5.limb.trans (congrArg Prod.fst value5)
  let st6 := execute (readPool start 158 40 :: correctionLast) st5
  have h6 := correction_last_effect st5 base start h5.live (position st5 base start 151 pc5) (by omega)
  have pc6 : st6.rip = base + BitVec.ofNat 64 (start + 191) := by
    rw [h6.pc, pc5, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have memory6 : st6.mem = s.mem := h6.memory.trans memory5
  let a6 := multiplyAccumulate (constantWord s base 40) mulFactor a5.2 (s.regs.get .r13)
  have reg6 : st5.regs.get .r13 = s.regs.get .r13 :=
    (h5.kept .r13 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h4.kept .r13 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h3.kept .r13 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .r13 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .r13 (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r13 (by decide))))))
  have factor6 : st5.regs.get .rcx = mulFactor :=
    (h5.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h4.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h3.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .rcx (by simp [writesLimb, lastCorrectionClobbers])).trans (factor0)))))
  have value6 : multiplyAccumulate (constantWord st5 base 40) (st5.regs.get .rcx) (st5.regs.get .rbp) (st5.regs.get .r13) = a6 := by
    rw [factor6, reg6, carry5]
    simp only [constantWord, memory5, a6]
  have val6 : st6.regs.get .r12 = a6.1 := h6.low.trans (congrArg Prod.fst value6)
  have final_r14 : st5.regs.get .r14 = s.regs.get .r14 :=
    (h5.kept .r14 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h4.kept .r14 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h3.kept .r14 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .r14 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .r14 (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r14 (by decide))))))
  have final_r15 : st5.regs.get .r15 = s.regs.get .r15 :=
    (h5.kept .r15 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h4.kept .r15 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h3.kept .r15 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h2.kept .r15 (by simp [writesLimb, lastCorrectionClobbers])).trans ((h1.kept .r15 (by simp [writesLimb, lastCorrectionClobbers])).trans (keep0 .r15 (by decide))))))
  have run : execute (correction start) s = st6 := by
    have segments : correction start = factor start ++
      (readPool start 18 0 :: firstLimb) ++
      (readPool start 38 8 :: correctionLimb .r9 .r8) ++
      (readPool start 68 16 :: correctionLimb .r10 .r9) ++
      (readPool start 98 24 :: correctionLimb .r11 .r10) ++
      (readPool start 128 32 :: correctionLimb .r12 .r11) ++
      (readPool start 158 40 :: correctionLast) := rfl
    rw [segments]
    simp only [execute_append, st6, st5, st4, st3, st2, st1, st0]
  rw [run]
  refine ⟨?_, memory6, h6.live, pc6, ?_⟩
  · have high := h6.high
    have top := h6.top
    rw [value6, final_r14] at high
    rw [value6, final_r14, final_r15] at top
    let upper := addWord (s.regs.get .r14) a6.2 false
    change [st6.regs.get .r8, st6.regs.get .r9, st6.regs.get .r10, st6.regs.get .r11,
      st6.regs.get .r12, st6.regs.get .r13, st6.regs.get .r14] =
      [a2.1, a3.1, a4.1, a5.1, a6.1, upper.1, (addWord (s.regs.get .r15) 0#64 upper.2).1]
    rw [h6.kept .r8 (by simp [writesLimb, lastCorrectionClobbers]),
      h6.kept .r9 (by simp [writesLimb, lastCorrectionClobbers]),
      h6.kept .r10 (by simp [writesLimb, lastCorrectionClobbers]),
      h6.kept .r11 (by simp [writesLimb, lastCorrectionClobbers]),
      h5.kept .r8 (by simp [writesLimb, lastCorrectionClobbers]),
      h5.kept .r9 (by simp [writesLimb, lastCorrectionClobbers]),
      h5.kept .r10 (by simp [writesLimb, lastCorrectionClobbers]),
      h4.kept .r8 (by simp [writesLimb, lastCorrectionClobbers]),
      h4.kept .r9 (by simp [writesLimb, lastCorrectionClobbers]),
      h3.kept .r8 (by simp [writesLimb, lastCorrectionClobbers]),
      val2, val3, val4, val5, val6, high, top]
  · intro r held
    simp only [fixedRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl <;>
      exact (h6.kept _ (by simp [lastCorrectionClobbers])).trans ((h5.kept _ (by simp [writesLimb])).trans
        ((h4.kept _ (by simp [writesLimb])).trans ((h3.kept _ (by simp [writesLimb])).trans
        ((h2.kept _ (by simp [writesLimb])).trans ((h1.kept _ (by simp [writesLimb])).trans (keep0 _ (by decide)))))))

end Crypto.BlsFpMul.X86_64.StandardCall
