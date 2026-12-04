import Proofs.BlsFpMul.X86Limbs
import Proofs.BlsFpMul.Words
import Proofs.KzgFrMul.X86ProductChain

namespace Crypto.BlsFpMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word addWord)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open Crypto.Kzg.FrMul (multiplyAccumulate multiplyLimbs)
open Crypto.Kzg.FrMul.X86_64 (addLimb firstLimb clear clear_effect inputWord)

def digitPrefix (off : Word) (width : Nat) : List Instr := [clear .r15, loadWord .rcx .rbx off width]

theorem digit_prefix_effect (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    let out := execute (digitPrefix off width) s
    out.regs = (s.regs.set .r15 0#64).set .rcx (inputWord s .rbx off) ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [digitPrefix, execute, clear_effect, load_word_effect,
    inputWord, Regs.get_set_ne, live]

theorem execute_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

def firstWithLoad : List Instr := loadWord .rax .rsi 0 3 :: firstLimb

def limbWithLoad (dst : GPR) (off : Word) : List Instr := loadWord .rax .rsi off 4 :: addLimb dst

def lastWithLoad : List Instr := loadWord .rax .rsi 40 4 :: lastProduct

private theorem productShape (off : Word) (width : Nat) : product off width =
    (((((digitPrefix off width ++ firstWithLoad) ++ limbWithLoad .r9 8) ++ limbWithLoad .r10 16) ++
      limbWithLoad .r11 24) ++ limbWithLoad .r12 32) ++ lastWithLoad := by rfl

structure MiddleLimb (s u : Cpu) (acc : GPR) (expected : Word × Word) : Prop where
  value : u.regs.get acc = expected.1
  carry : u.regs.get .rbp = expected.2
  live : u.ms = none
  memory : u.mem = s.mem
  kept : ∀ r ∉ writesLimb acc, u.regs.get r = s.regs.get r

private theorem not_written_rax (r acc : GPR) (outside : r ∉ writesLimb acc) : r ≠ .rax := by
  intro h
  subst r
  exact outside (by simp [writesLimb])

theorem first_effect (s : Cpu) (live : s.ms = none) :
    MiddleLimb s (execute firstWithLoad s) .r8
      (multiplyAccumulate (inputWord s .rsi 0) (s.regs.get .rcx) 0#64 (s.regs.get .r8)) := by
  let loaded := X86.step (loadWord .rax .rsi 0 3) s
  have load := load_word_effect s .rax .rsi 0 3 live
  have ready : loaded.ms = none := congrArg Cpu.ms load |>.trans live
  obtain ⟨value, carry, _, memory, finish⟩ := first_limb_effect loaded ready
  have loadRegs : loaded.regs = s.regs.set .rax (inputWord s .rsi 0) := congrArg Cpu.regs load
  have loadMem : loaded.mem = s.mem := by
    have after := congrArg Cpu.mem load
    exact after
  have limbs : execute firstWithLoad s = execute firstLimb loaded := rfl
  have readRax : loaded.regs.get .rax = inputWord s .rsi 0 := by rw [loadRegs, Regs.get_set_same]
  have readRcx : loaded.regs.get .rcx = s.regs.get .rcx := by rw [loadRegs, Regs.get_set_ne _ _ _ _ (by first | decide | simp [writesLimb, lastClobbers])]
  have readR8 : loaded.regs.get .r8 = s.regs.get .r8 := by rw [loadRegs, Regs.get_set_ne _ _ _ _ (by first | decide | simp [writesLimb, lastClobbers])]
  rw [readRax, readRcx, readR8] at value carry
  rw [limbs]
  refine ⟨value, carry, finish, memory.trans loadMem, ?_⟩
  intro r never
  refine (first_preserved loaded ready r never).trans ?_
  rw [loadRegs, Regs.get_set_ne _ _ _ _ (Ne.symm (not_written_rax r .r8 never))]

theorem limb_effect (s : Cpu) (acc : GPR) (off : Word) (live : s.ms = none)
    (valid : acc ∈ ([.r9, .r10, .r11, .r12, .r13] : List GPR)) :
    MiddleLimb s (execute (limbWithLoad acc off) s) acc
      (multiplyAccumulate (inputWord s .rsi off) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get acc)) := by
  let loaded := X86.step (loadWord .rax .rsi off 4) s
  have load := load_word_effect s .rax .rsi off 4 live
  have ready : loaded.ms = none := congrArg Cpu.ms load |>.trans live
  obtain ⟨value, carry, _, memory, finish⟩ := add_limb_effect loaded ready acc valid
  have selected : acc ≠ .rax := by
    have particular : ∀ r : GPR, r ∈ ([.r9, .r10, .r11, .r12, .r13] : List GPR) → r ≠ .rax := by decide +kernel
    exact particular acc valid
  have loadRegs : loaded.regs = s.regs.set .rax (inputWord s .rsi off) := congrArg Cpu.regs load
  have loadMem : loaded.mem = s.mem := by
    have after := congrArg Cpu.mem load
    exact after
  have limbs : execute (limbWithLoad acc off) s = execute (addLimb acc) loaded := rfl
  have readRax : loaded.regs.get .rax = inputWord s .rsi off := by rw [loadRegs, Regs.get_set_same]
  have unchanged (r : GPR) (h : r ≠ .rax) : loaded.regs.get r = s.regs.get r := by
    rw [loadRegs, Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  rw [readRax, unchanged .rcx (by first | decide | simp [writesLimb, lastClobbers]), unchanged .rbp (by first | decide | simp [writesLimb, lastClobbers]), unchanged acc selected] at value carry
  rw [limbs]
  refine ⟨value, carry, finish, memory.trans loadMem, ?_⟩
  intro r never
  exact (limb_preserved loaded ready acc r valid never).trans (unchanged r (not_written_rax r acc never))

def lastClobbers : List GPR := [.rax, .rdx, .r13, .r14, .r15]

structure LastLimb (s u : Cpu) (expected : Word × Word) : Prop where
  value : u.regs.get .r13 = expected.1
  upper : u.regs.get .r14 = (addWord (s.regs.get .r14) expected.2 false).1
  highest : u.regs.get .r15 =
    (addWord (s.regs.get .r15) 0 (addWord (s.regs.get .r14) expected.2 false).2).1
  live : u.ms = none
  memory : u.mem = s.mem
  kept : ∀ r ∉ lastClobbers, u.regs.get r = s.regs.get r

theorem last_effect (s : Cpu) (live : s.ms = none) :
    LastLimb s (execute lastWithLoad s)
      (multiplyAccumulate (inputWord s .rsi 40) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r13)) := by
  let loaded := X86.step (loadWord .rax .rsi 40 4) s
  have load := load_word_effect s .rax .rsi 40 4 live
  have ready : loaded.ms = none := congrArg Cpu.ms load |>.trans live
  obtain ⟨value, upper, high, _, memory, finish⟩ := last_limb_effect loaded ready
  have loadRegs : loaded.regs = s.regs.set .rax (inputWord s .rsi 40) := congrArg Cpu.regs load
  have loadMem : loaded.mem = s.mem := by
    have after := congrArg Cpu.mem load
    exact after
  have limbs : execute lastWithLoad s = execute lastProduct loaded := rfl
  have readRax : loaded.regs.get .rax = inputWord s .rsi 40 := by rw [loadRegs, Regs.get_set_same]
  have unchanged (r : GPR) (h : r ≠ .rax) : loaded.regs.get r = s.regs.get r := by
    rw [loadRegs, Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  rw [readRax, unchanged .rcx (by first | decide | simp [writesLimb, lastClobbers]), unchanged .rbp (by first | decide | simp [writesLimb, lastClobbers]), unchanged .r13 (by first | decide | simp [writesLimb, lastClobbers])] at value upper high
  rw [unchanged .r14 (by first | decide | simp [writesLimb, lastClobbers])] at upper high
  rw [unchanged .r15 (by first | decide | simp [writesLimb, lastClobbers])] at high
  rw [limbs]
  refine ⟨value, upper, high, finish, memory.trans loadMem, ?_⟩
  intro r never
  have outside : r ≠ .rax := by
    intro e
    subst r
    exact never (by simp [lastClobbers])
  exact (last_preserved loaded ready r never).trans (unchanged r outside)

private theorem loaded_pc (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    let loaded := X86.step (loadWord .rax .rsi off width) s
    loaded.rip = s.rip + BitVec.ofNat 64 width ∧ loaded.ms = none := by
  have load := load_word_effect s .rax .rsi off width live
  exact ⟨congrArg Cpu.rip load, (congrArg Cpu.ms load).trans live⟩

private theorem first_with_load_pc (s : Cpu) (live : s.ms = none) :
    (execute firstWithLoad s).rip = s.rip + 16#64 := by
  let loaded := X86.step (loadWord .rax .rsi 0 3) s
  obtain ⟨pc, ready⟩ := loaded_pc s 0 3 live
  change (execute firstLimb loaded).rip = _
  rw [first_pc loaded ready, pc, BitVec.add_assoc]
  rfl

private theorem middle_with_load_pc (s : Cpu) (acc : GPR) (off : Word) (live : s.ms = none)
    (known : acc ∈ ([.r9, .r10, .r11, .r12, .r13] : List GPR)) :
    (execute (limbWithLoad acc off) s).rip = s.rip + 24#64 := by
  let loaded := X86.step (loadWord .rax .rsi off 4) s
  obtain ⟨pc, ready⟩ := loaded_pc s off 4 live
  change (execute (addLimb acc) loaded).rip = _
  rw [middle_product_pc loaded ready acc known, pc, BitVec.add_assoc]
  rfl

private theorem last_with_load_pc (s : Cpu) (live : s.ms = none) :
    (execute lastWithLoad s).rip = s.rip + 28#64 := by
  let loaded := X86.step (loadWord .rax .rsi 40 4) s
  obtain ⟨pc, ready⟩ := loaded_pc s 40 4 live
  change (execute lastProduct loaded).rip = _
  rw [last_product_pc loaded ready, pc, BitVec.add_assoc]
  rfl


def modulusRemainder (s : Cpu) : List Word :=
  [s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11, s.regs.get .r12, s.regs.get .r13]

def fetchedLeft (s : Cpu) : List Word :=
  [inputWord s .rsi 0, inputWord s .rsi 8, inputWord s .rsi 16, inputWord s .rsi 24,
    inputWord s .rsi 32, inputWord s .rsi 40]

def fixedRegisters : List GPR := [.rsi, .rbx, .rsp, .rdi]

def BodyFrame (s t : Cpu) : Prop := ∀ r ∈ fixedRegisters, t.regs.get r = s.regs.get r

def topPlusOne (s : Cpu) : List Word := modulusRemainder s ++ [s.regs.get .r14, s.regs.get .r15]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9500000 in
theorem product_effect (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    let out := execute (product off width) s
    topPlusOne out = productWords (fetchedLeft s) (modulusRemainder s)
      (inputWord s .rbx off) (s.regs.get .r14) ∧
    out.mem = s.mem ∧ out.ms = none ∧ BodyFrame s out ∧
      out.rip = s.rip + BitVec.ofNat 64 (143 + width) := by
  let st0 := execute (digitPrefix off width) s
  let digit := inputWord s .rbx off
  obtain ⟨registers, mem0, live0⟩ := digit_prefix_effect s off width live
  have rcx0 : st0.regs.get .rcx = digit := by rw [registers, Regs.get_set_same]
  have top0 : st0.regs.get .r15 = 0#64 := by
    rw [registers, Regs.get_set_ne _ _ _ _ (by first | decide | simp [writesLimb, lastClobbers]), Regs.get_set_same]
  have keep0 (r : GPR) (ne1 : r ≠ .rcx) (ne2 : r ≠ .r15) : st0.regs.get r = s.regs.get r := by
    rw [registers, Regs.get_set_ne _ _ _ _ (Ne.symm ne1), Regs.get_set_ne _ _ _ _ (Ne.symm ne2)]
  let st1 := execute firstWithLoad st0
  have h1 := first_effect st0 live0
  let out1 := multiplyAccumulate (inputWord s .rsi 0) digit 0#64 (s.regs.get .r8)
  have keep1_rsi : st0.regs.get .rsi = s.regs.get .rsi := keep0 .rsi (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers])
  have keep1_r8 : st0.regs.get .r8 = s.regs.get .r8 := keep0 .r8 (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers])
  have digit1 : st0.regs.get .rcx = digit := rcx0
  have input1 : inputWord st0 .rsi 0 = inputWord s .rsi 0 := by
    rw [inputWord, mem0, keep1_rsi]
    rfl
  have expected1 : multiplyAccumulate (inputWord st0 .rsi 0) (st0.regs.get .rcx) 0#64 (st0.regs.get .r8) = out1 := by
    rw [input1, digit1, keep1_r8]
  have carry1 : st1.regs.get .rbp = out1.2 := h1.carry.trans (congrArg Prod.snd expected1)
  have val1 : st1.regs.get .r8 = out1.1 := h1.value.trans (congrArg Prod.fst expected1)
  let st2 := execute (limbWithLoad .r9 8) st1
  have h2 := limb_effect st1 .r9 8 h1.live (by first | decide | simp [writesLimb, lastClobbers])
  let out2 := multiplyAccumulate (inputWord s .rsi 8) digit out1.2 (s.regs.get .r9)
  have mem1 : st1.mem = s.mem := h1.memory.trans mem0
  have keep2_rsi : st1.regs.get .rsi = s.regs.get .rsi := (h1.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .rsi (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers]))
  have keep2_r9 : st1.regs.get .r9 = s.regs.get .r9 := (h1.kept .r9 (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .r9 (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers]))
  have digit2 : st1.regs.get .rcx = digit := (h1.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans (rcx0)
  have input2 : inputWord st1 .rsi 8 = inputWord s .rsi 8 := by
    rw [inputWord, mem1, keep2_rsi]
    rfl
  have expected2 : multiplyAccumulate (inputWord st1 .rsi 8) (st1.regs.get .rcx) (st1.regs.get .rbp) (st1.regs.get .r9) = out2 := by
    rw [input2, digit2, keep2_r9, carry1]
  have carry2 : st2.regs.get .rbp = out2.2 := h2.carry.trans (congrArg Prod.snd expected2)
  have val2 : st2.regs.get .r9 = out2.1 := h2.value.trans (congrArg Prod.fst expected2)
  let st3 := execute (limbWithLoad .r10 16) st2
  have h3 := limb_effect st2 .r10 16 h2.live (by first | decide | simp [writesLimb, lastClobbers])
  let out3 := multiplyAccumulate (inputWord s .rsi 16) digit out2.2 (s.regs.get .r10)
  have mem2 : st2.mem = s.mem := h2.memory.trans mem1
  have keep3_rsi : st2.regs.get .rsi = s.regs.get .rsi := (h2.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .rsi (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers])))
  have keep3_r10 : st2.regs.get .r10 = s.regs.get .r10 := (h2.kept .r10 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .r10 (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .r10 (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers])))
  have digit3 : st2.regs.get .rcx = digit := (h2.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans (rcx0))
  have input3 : inputWord st2 .rsi 16 = inputWord s .rsi 16 := by
    rw [inputWord, mem2, keep3_rsi]
    rfl
  have expected3 : multiplyAccumulate (inputWord st2 .rsi 16) (st2.regs.get .rcx) (st2.regs.get .rbp) (st2.regs.get .r10) = out3 := by
    rw [input3, digit3, keep3_r10, carry2]
  have carry3 : st3.regs.get .rbp = out3.2 := h3.carry.trans (congrArg Prod.snd expected3)
  have val3 : st3.regs.get .r10 = out3.1 := h3.value.trans (congrArg Prod.fst expected3)
  let st4 := execute (limbWithLoad .r11 24) st3
  have h4 := limb_effect st3 .r11 24 h3.live (by first | decide | simp [writesLimb, lastClobbers])
  let out4 := multiplyAccumulate (inputWord s .rsi 24) digit out3.2 (s.regs.get .r11)
  have mem3 : st3.mem = s.mem := h3.memory.trans mem2
  have keep4_rsi : st3.regs.get .rsi = s.regs.get .rsi := (h3.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .rsi (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers]))))
  have keep4_r11 : st3.regs.get .r11 = s.regs.get .r11 := (h3.kept .r11 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .r11 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .r11 (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .r11 (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers]))))
  have digit4 : st3.regs.get .rcx = digit := (h3.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans (rcx0)))
  have input4 : inputWord st3 .rsi 24 = inputWord s .rsi 24 := by
    rw [inputWord, mem3, keep4_rsi]
    rfl
  have expected4 : multiplyAccumulate (inputWord st3 .rsi 24) (st3.regs.get .rcx) (st3.regs.get .rbp) (st3.regs.get .r11) = out4 := by
    rw [input4, digit4, keep4_r11, carry3]
  have carry4 : st4.regs.get .rbp = out4.2 := h4.carry.trans (congrArg Prod.snd expected4)
  have val4 : st4.regs.get .r11 = out4.1 := h4.value.trans (congrArg Prod.fst expected4)
  let st5 := execute (limbWithLoad .r12 32) st4
  have h5 := limb_effect st4 .r12 32 h4.live (by first | decide | simp [writesLimb, lastClobbers])
  let out5 := multiplyAccumulate (inputWord s .rsi 32) digit out4.2 (s.regs.get .r12)
  have mem4 : st4.mem = s.mem := h4.memory.trans mem3
  have keep5_rsi : st4.regs.get .rsi = s.regs.get .rsi := (h4.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .rsi (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers])))))
  have keep5_r12 : st4.regs.get .r12 = s.regs.get .r12 := (h4.kept .r12 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .r12 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .r12 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .r12 (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .r12 (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers])))))
  have digit5 : st4.regs.get .rcx = digit := (h4.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans (rcx0))))
  have input5 : inputWord st4 .rsi 32 = inputWord s .rsi 32 := by
    rw [inputWord, mem4, keep5_rsi]
    rfl
  have expected5 : multiplyAccumulate (inputWord st4 .rsi 32) (st4.regs.get .rcx) (st4.regs.get .rbp) (st4.regs.get .r12) = out5 := by
    rw [input5, digit5, keep5_r12, carry4]
  have carry5 : st5.regs.get .rbp = out5.2 := h5.carry.trans (congrArg Prod.snd expected5)
  have val5 : st5.regs.get .r12 = out5.1 := h5.value.trans (congrArg Prod.fst expected5)
  let st6 := execute lastWithLoad st5
  have h6 := last_effect st5 h5.live
  let out6 := multiplyAccumulate (inputWord s .rsi 40) digit out5.2 (s.regs.get .r13)
  have mem5 : st5.mem = s.mem := h5.memory.trans mem4
  have keep6_rsi : st5.regs.get .rsi = s.regs.get .rsi := (h5.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h4.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rsi (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .rsi (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers]))))))
  have keep6_r13 : st5.regs.get .r13 = s.regs.get .r13 := (h5.kept .r13 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h4.kept .r13 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .r13 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .r13 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .r13 (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .r13 (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers]))))))
  have digit6 : st5.regs.get .rcx = digit := (h5.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h4.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .rcx (by first | decide | simp [writesLimb, lastClobbers])).trans (rcx0)))))
  have input6 : inputWord st5 .rsi 40 = inputWord s .rsi 40 := by
    rw [inputWord, mem5, keep6_rsi]
    rfl
  have expected6 : multiplyAccumulate (inputWord st5 .rsi 40) (st5.regs.get .rcx) (st5.regs.get .rbp) (st5.regs.get .r13) = out6 := by
    rw [input6, digit6, keep6_r13, carry5]
  have val6 : st6.regs.get .r13 = out6.1 := h6.value.trans (congrArg Prod.fst expected6)

  have rhigh : st5.regs.get .r14 = s.regs.get .r14 :=
    (h5.kept .r14 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h4.kept .r14 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .r14 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .r14 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .r14 (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 .r14 (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers]))))))
  have rtop : st5.regs.get .r15 = 0#64 :=
    (h5.kept .r15 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h4.kept .r15 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept .r15 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h2.kept .r15 (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept .r15 (by first | decide | simp [writesLimb, lastClobbers])).trans (top0)))))

  have shape : execute (product off width) s = st6 := by
    simp only [productShape, execute_append, st6, st5, st4, st3, st2, st1, st0]
  change topPlusOne (execute (product off width) s) = _ ∧ (execute (product off width) s).mem = _ ∧ _
  rw [shape]
  refine ⟨?_, h6.memory.trans mem5, h6.live, ?_, ?_⟩
  · let high := addWord (s.regs.get .r14) out6.2 false
    have second := h6.upper
    have third := h6.highest
    rw [expected6, rhigh] at second
    rw [expected6, rhigh, rtop] at third
    change [st6.regs.get .r8, st6.regs.get .r9, st6.regs.get .r10, st6.regs.get .r11,
      st6.regs.get .r12, st6.regs.get .r13, st6.regs.get .r14, st6.regs.get .r15] =
      [out1.1, out2.1, out3.1, out4.1, out5.1, out6.1, high.1, BitVec.ofNat 64 high.2.toNat]
    rw [h6.kept .r8 (by first | decide | simp [writesLimb, lastClobbers]), h6.kept .r9 (by first | decide | simp [writesLimb, lastClobbers]), h6.kept .r10 (by first | decide | simp [writesLimb, lastClobbers]),
      h6.kept .r11 (by first | decide | simp [writesLimb, lastClobbers]), h6.kept .r12 (by first | decide | simp [writesLimb, lastClobbers]), h5.kept .r8 (by first | decide | simp [writesLimb, lastClobbers]),
      h5.kept .r9 (by first | decide | simp [writesLimb, lastClobbers]), h5.kept .r10 (by first | decide | simp [writesLimb, lastClobbers]), h5.kept .r11 (by first | decide | simp [writesLimb, lastClobbers]),
      h4.kept .r8 (by first | decide | simp [writesLimb, lastClobbers]), h4.kept .r9 (by first | decide | simp [writesLimb, lastClobbers]), h4.kept .r10 (by first | decide | simp [writesLimb, lastClobbers]),
      h3.kept .r8 (by first | decide | simp [writesLimb, lastClobbers]), h3.kept .r9 (by first | decide | simp [writesLimb, lastClobbers]), h2.kept .r8 (by first | decide | simp [writesLimb, lastClobbers]),
      val1, val2, val3, val4, val5, val6, second, third]
    have hzero (w : Word) : (0 : Word) + w = w := BitVec.zero_add w
    simp only [Crypto.Poly1305.addWord_result, BitVec.zero_add, high, hzero]
  · intro r kept
    simp only [fixedRegisters, List.mem_cons, List.not_mem_nil, or_false] at kept
    rcases kept with rfl | rfl | rfl | rfl <;>
      exact (h6.kept _ (by first | decide | simp [writesLimb, lastClobbers])).trans ((h5.kept _ (by first | decide | simp [writesLimb, lastClobbers])).trans
        ((h4.kept _ (by first | decide | simp [writesLimb, lastClobbers])).trans ((h3.kept _ (by first | decide | simp [writesLimb, lastClobbers])).trans
        ((h2.kept _ (by first | decide | simp [writesLimb, lastClobbers])).trans ((h1.kept _ (by first | decide | simp [writesLimb, lastClobbers])).trans (keep0 _ (by first | decide | simp [writesLimb, lastClobbers]) (by first | decide | simp [writesLimb, lastClobbers])))))))
  · have startPC : st0.rip = s.rip + (3#64 + BitVec.ofNat 64 width) := digit_prefix_pc s off width live
    change (execute lastWithLoad st5).rip = _
    rw [last_with_load_pc st5 h5.live, middle_with_load_pc st4 .r12 32 h4.live (by first | decide | simp [writesLimb, lastClobbers]),
      middle_with_load_pc st3 .r11 24 h3.live (by first | decide | simp [writesLimb, lastClobbers]), middle_with_load_pc st2 .r10 16 h2.live (by first | decide | simp [writesLimb, lastClobbers]),
      middle_with_load_pc st1 .r9 8 h1.live (by first | decide | simp [writesLimb, lastClobbers]), first_with_load_pc st0 live0,
      startPC]
    rw [show BitVec.ofNat 64 (143 + width) = 143#64 + BitVec.ofNat 64 width from BitVec.ofNat_add ..]
    rw [show (143#64) = 3#64 + (16#64 + 24#64 + 24#64 + 24#64 + 24#64 + 28#64) by decide +kernel]
    ac_rfl

end Crypto.BlsFpMul.X86_64
