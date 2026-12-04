import Proofs.KzgFrMul.X86Products

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word addWord)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

private theorem execute_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

def firstWithLoad : List Instr := loadWord .rax .rsi 0 3 :: firstLimb

def limbWithLoad (dst : GPR) (off : Word) : List Instr := loadWord .rax .rsi off 4 :: addLimb dst

def lastWithLoad : List Instr := loadWord .rax .rsi 24 4 :: lastProductLimb

private theorem productShape (off : Word) (width : Nat) : productCode off width =
    (((digitPrefix off width ++ firstWithLoad) ++ limbWithLoad .r9 8) ++ limbWithLoad .r10 16) ++ lastWithLoad := by
  simp only [productCode, firstWithLoad, limbWithLoad, lastWithLoad, List.append_assoc,
    List.singleton_append]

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
  have readRcx : loaded.regs.get .rcx = s.regs.get .rcx := by rw [loadRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  have readR8 : loaded.regs.get .r8 = s.regs.get .r8 := by rw [loadRegs, Regs.get_set_ne _ _ _ _ (by decide)]
  rw [readRax, readRcx, readR8] at value carry
  rw [limbs]
  refine ⟨value, carry, finish, memory.trans loadMem, ?_⟩
  intro r never
  refine (first_preserved loaded ready r never).trans ?_
  rw [loadRegs, Regs.get_set_ne _ _ _ _ (Ne.symm (not_written_rax r .r8 never))]

theorem limb_effect (s : Cpu) (acc : GPR) (off : Word) (live : s.ms = none)
    (valid : acc ∈ ([.r9, .r10, .r11] : List GPR)) :
    MiddleLimb s (execute (limbWithLoad acc off) s) acc
      (multiplyAccumulate (inputWord s .rsi off) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get acc)) := by
  let loaded := X86.step (loadWord .rax .rsi off 4) s
  have load := load_word_effect s .rax .rsi off 4 live
  have ready : loaded.ms = none := congrArg Cpu.ms load |>.trans live
  obtain ⟨value, carry, _, memory, finish⟩ := add_limb_effect loaded ready acc valid
  have selected : acc ≠ .rax := by
    have particular : ∀ r : GPR, r ∈ ([.r9, .r10, .r11] : List GPR) → r ≠ .rax := by decide +kernel
    exact particular acc valid
  have loadRegs : loaded.regs = s.regs.set .rax (inputWord s .rsi off) := congrArg Cpu.regs load
  have loadMem : loaded.mem = s.mem := by
    have after := congrArg Cpu.mem load
    exact after
  have limbs : execute (limbWithLoad acc off) s = execute (addLimb acc) loaded := rfl
  have readRax : loaded.regs.get .rax = inputWord s .rsi off := by rw [loadRegs, Regs.get_set_same]
  have unchanged (r : GPR) (h : r ≠ .rax) : loaded.regs.get r = s.regs.get r := by
    rw [loadRegs, Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  rw [readRax, unchanged .rcx (by decide), unchanged .rbp (by decide), unchanged acc selected] at value carry
  rw [limbs]
  refine ⟨value, carry, finish, memory.trans loadMem, ?_⟩
  intro r never
  exact (limb_preserved loaded ready acc r valid never).trans (unchanged r (not_written_rax r acc never))

def lastClobbers : List GPR := [.rax, .rdx, .r11, .r12, .r13]

structure LastLimb (s u : Cpu) (expected : Word × Word) : Prop where
  value : u.regs.get .r11 = expected.1
  upper : u.regs.get .r12 = (addWord (s.regs.get .r12) expected.2 false).1
  highest : u.regs.get .r13 =
    (addWord (s.regs.get .r13) 0 (addWord (s.regs.get .r12) expected.2 false).2).1
  live : u.ms = none
  memory : u.mem = s.mem
  kept : ∀ r ∉ lastClobbers, u.regs.get r = s.regs.get r

theorem last_effect (s : Cpu) (live : s.ms = none) :
    LastLimb s (execute lastWithLoad s)
      (multiplyAccumulate (inputWord s .rsi 24) (s.regs.get .rcx) (s.regs.get .rbp) (s.regs.get .r11)) := by
  let loaded := X86.step (loadWord .rax .rsi 24 4) s
  have load := load_word_effect s .rax .rsi 24 4 live
  have ready : loaded.ms = none := congrArg Cpu.ms load |>.trans live
  obtain ⟨value, upper, high, _, memory, finish⟩ := last_limb_effect loaded ready
  have loadRegs : loaded.regs = s.regs.set .rax (inputWord s .rsi 24) := congrArg Cpu.regs load
  have loadMem : loaded.mem = s.mem := by
    have after := congrArg Cpu.mem load
    exact after
  have limbs : execute lastWithLoad s = execute lastProductLimb loaded := rfl
  have readRax : loaded.regs.get .rax = inputWord s .rsi 24 := by rw [loadRegs, Regs.get_set_same]
  have unchanged (r : GPR) (h : r ≠ .rax) : loaded.regs.get r = s.regs.get r := by
    rw [loadRegs, Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  rw [readRax, unchanged .rcx (by decide), unchanged .rbp (by decide), unchanged .r11 (by decide)] at value upper high
  rw [unchanged .r12 (by decide)] at upper high
  rw [unchanged .r13 (by decide)] at high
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
    (known : acc ∈ ([.r9, .r10, .r11] : List GPR)) :
    (execute (limbWithLoad acc off) s).rip = s.rip + 24#64 := by
  let loaded := X86.step (loadWord .rax .rsi off 4) s
  obtain ⟨pc, ready⟩ := loaded_pc s off 4 live
  change (execute (addLimb acc) loaded).rip = _
  rw [middle_product_pc loaded ready acc known, pc, BitVec.add_assoc]
  rfl

private theorem last_with_load_pc (s : Cpu) (live : s.ms = none) :
    (execute lastWithLoad s).rip = s.rip + 28#64 := by
  let loaded := X86.step (loadWord .rax .rsi 24 4) s
  obtain ⟨pc, ready⟩ := loaded_pc s 24 4 live
  change (execute lastProductLimb loaded).rip = _
  rw [last_product_pc loaded ready, pc, BitVec.add_assoc]
  rfl

theorem product_pc (s : Cpu) (off : Word) (width : Nat) (live : s.ms = none) :
    (execute (productCode off width) s).rip = s.rip + BitVec.ofNat 64 (95 + width) := by
  let ready := execute (digitPrefix off width) s
  let first := execute firstWithLoad ready
  let second := execute (limbWithLoad .r9 8) first
  let third := execute (limbWithLoad .r10 16) second
  have live0 : ready.ms = none := (digit_prefix_effect s off width live).2.2
  have live1 : first.ms = none := (first_effect ready live0).live
  have live2 : second.ms = none := (limb_effect first .r9 8 live1 (by simp)).live
  have live3 : third.ms = none := (limb_effect second .r10 16 live2 (by simp)).live
  rw [productShape, execute_append, execute_append, execute_append, execute_append]
  change (execute lastWithLoad third).rip = _
  rw [last_with_load_pc third live3, middle_with_load_pc second .r10 16 live2 (by simp),
    middle_with_load_pc first .r9 8 live1 (by simp), first_with_load_pc ready live0, digit_prefix_pc s off width live]
  have widthEq : BitVec.ofNat 64 (95 + width) = 95#64 + BitVec.ofNat 64 width := BitVec.ofNat_add ..
  rw [widthEq]
  rw [show (95#64) = 3#64 + (16#64 + 24#64 + 24#64 + 28#64) by decide +kernel]
  ac_rfl

private theorem input_preserved {s u : Cpu} (memory : u.mem = s.mem)
    (pointer : u.regs.get .rsi = s.regs.get .rsi) (off : Word) :
    inputWord u .rsi off = inputWord s .rsi off := by
  simp only [inputWord, memory, pointer]

def fixedRegisters : List GPR := [.rsi, .rbx, .rsp, .rdi, .r14, .r15]

def BodyFrame (s t : Cpu) : Prop := ∀ r ∈ fixedRegisters, t.regs.get r = s.regs.get r

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem product_effect (s : Cpu) (offset : Word) (width : Nat) (live : s.ms = none) :
    let out := execute (productCode offset width) s
    topPlusOne out = productWords (inputWord s .rsi 0) (inputWord s .rsi 8)
      (inputWord s .rsi 16) (inputWord s .rsi 24) (inputWord s .rbx offset) s ∧
    out.mem = s.mem ∧ out.ms = none ∧ BodyFrame s out := by
  let ready := execute (digitPrefix offset width) s
  let first := execute firstWithLoad ready
  let second := execute (limbWithLoad .r9 8) first
  let third := execute (limbWithLoad .r10 16) second
  let out := execute lastWithLoad third
  obtain ⟨regs, mem0, live0⟩ := digit_prefix_effect s offset width live
  let digit := inputWord s .rbx offset
  have right : ready.regs.get .rcx = digit := by rw [regs, Regs.get_set_same]
  have highest : ready.regs.get .r13 = 0#64 := by
    rw [regs, Regs.get_set_ne _ _ _ _ (by simp [writesLimb, lastClobbers]), Regs.get_set_same]
  have kept0 (r : GPR) (a : r ≠ .rcx) (b : r ≠ .r13) : ready.regs.get r = s.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b)]
  have firstRun := first_effect ready live0
  have secondRun := limb_effect first .r9 8 firstRun.live (by simp [writesLimb, lastClobbers])
  have thirdRun := limb_effect second .r10 16 secondRun.live (by simp [writesLimb, lastClobbers])
  have lastRun := last_effect third thirdRun.live
  have mem1 : first.mem = s.mem := firstRun.memory.trans mem0
  have mem2 : second.mem = s.mem := secondRun.memory.trans mem1
  have mem3 : third.mem = s.mem := thirdRun.memory.trans mem2
  have kept1 (r : GPR) (p0 : r ≠ .rcx) (p1 : r ≠ .r13) (outside : r ∉ writesLimb .r8) :
      first.regs.get r = s.regs.get r := (firstRun.kept r outside).trans (kept0 r p0 p1)
  have kept2 (r : GPR) (p0 : r ≠ .rcx) (p1 : r ≠ .r13) (a : r ∉ writesLimb .r8)
      (b : r ∉ writesLimb .r9) : second.regs.get r = s.regs.get r := (secondRun.kept r b).trans (kept1 r p0 p1 a)
  have kept3 (r : GPR) (p0 : r ≠ .rcx) (p1 : r ≠ .r13) (a : r ∉ writesLimb .r8)
      (b : r ∉ writesLimb .r9) (c : r ∉ writesLimb .r10) : third.regs.get r = s.regs.get r :=
    (thirdRun.kept r c).trans (kept2 r p0 p1 a b)
  let r0 := multiplyAccumulate (inputWord s .rsi 0) digit 0#64 (s.regs.get .r8)
  let r1 := multiplyAccumulate (inputWord s .rsi 8) digit r0.2 (s.regs.get .r9)
  let r2 := multiplyAccumulate (inputWord s .rsi 16) digit r1.2 (s.regs.get .r10)
  let r3 := multiplyAccumulate (inputWord s .rsi 24) digit r2.2 (s.regs.get .r11)
  have args0 : multiplyAccumulate (inputWord ready .rsi 0) (ready.regs.get .rcx) 0#64 (ready.regs.get .r8) = r0 := by
    rw [input_preserved mem0 (kept0 .rsi (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])), right, kept0 .r8 (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])]
  have c0 : first.regs.get .rbp = r0.2 := firstRun.carry.trans (congrArg Prod.snd args0)
  have d1 : first.regs.get .rcx = digit := (firstRun.kept .rcx (by simp [writesLimb, lastClobbers])).trans right
  have d2 : second.regs.get .rcx = digit := (secondRun.kept .rcx (by simp [writesLimb, lastClobbers])).trans d1
  have d3 : third.regs.get .rcx = digit := (thirdRun.kept .rcx (by simp [writesLimb, lastClobbers])).trans d2
  have args1 : multiplyAccumulate (inputWord first .rsi 8) (first.regs.get .rcx) (first.regs.get .rbp) (first.regs.get .r9) = r1 := by
    rw [input_preserved mem1 (kept1 .rsi (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])), d1, c0,
      kept1 .r9 (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])]
  have c1 : second.regs.get .rbp = r1.2 := secondRun.carry.trans (congrArg Prod.snd args1)
  have args2 : multiplyAccumulate (inputWord second .rsi 16) (second.regs.get .rcx) (second.regs.get .rbp) (second.regs.get .r10) = r2 := by
    rw [input_preserved mem2 (kept2 .rsi (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])), d2, c1,
      kept2 .r10 (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])]
  have c2 : third.regs.get .rbp = r2.2 := thirdRun.carry.trans (congrArg Prod.snd args2)
  have args3 : multiplyAccumulate (inputWord third .rsi 24) (third.regs.get .rcx) (third.regs.get .rbp) (third.regs.get .r11) = r3 := by
    rw [input_preserved mem3 (kept3 .rsi (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])), d3, c2,
      kept3 .r11 (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])]
  have end12 : third.regs.get .r12 = s.regs.get .r12 := kept3 .r12 (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers]) (by simp [writesLimb, lastClobbers])
  have end13 : third.regs.get .r13 = 0#64 :=
    (thirdRun.kept .r13 (by simp [writesLimb, lastClobbers])).trans ((secondRun.kept .r13 (by simp [writesLimb, lastClobbers])).trans ((firstRun.kept .r13 (by simp [writesLimb, lastClobbers])).trans highest))
  have low0 : out.regs.get .r8 = r0.1 :=
    (lastRun.kept .r8 (by simp [writesLimb, lastClobbers])).trans ((thirdRun.kept .r8 (by simp [writesLimb, lastClobbers])).trans
      ((secondRun.kept .r8 (by simp [writesLimb, lastClobbers])).trans (firstRun.value.trans (congrArg Prod.fst args0))))
  have low1 : out.regs.get .r9 = r1.1 :=
    (lastRun.kept .r9 (by simp [writesLimb, lastClobbers])).trans ((thirdRun.kept .r9 (by simp [writesLimb, lastClobbers])).trans (secondRun.value.trans (congrArg Prod.fst args1)))
  have low2 : out.regs.get .r10 = r2.1 := (lastRun.kept .r10 (by simp [writesLimb, lastClobbers])).trans (thirdRun.value.trans (congrArg Prod.fst args2))
  have low3 : out.regs.get .r11 = r3.1 := lastRun.value.trans (congrArg Prod.fst args3)
  have mid4 := lastRun.upper
  have last5 := lastRun.highest
  rw [end12, args3] at mid4
  rw [end12, end13, args3] at last5
  have invariant (r : GPR) (shared : r ∈ fixedRegisters) : out.regs.get r = s.regs.get r := by
    simp only [fixedRegisters, List.mem_cons, List.not_mem_nil, or_false] at shared
    rcases shared with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (lastRun.kept _ (by simp [lastClobbers])).trans
        (kept3 _ (by decide) (by decide) (by simp [writesLimb]) (by simp [writesLimb]) (by simp [writesLimb]))
  have run : execute (productCode offset width) s = out := by
    rw [productShape]
    simp only [execute_append, out, third, second, first, ready]
  change topPlusOne (execute (productCode offset width) s) = _ ∧
    (execute (productCode offset width) s).mem = s.mem ∧ (execute (productCode offset width) s).ms = none ∧
      BodyFrame s (execute (productCode offset width) s)
  rw [run]
  refine ⟨?_, lastRun.memory.trans mem3, lastRun.live, invariant⟩
  let high := addWord (s.regs.get .r12) r3.2 false
  change [out.regs.get .r8, out.regs.get .r9, out.regs.get .r10, out.regs.get .r11,
    out.regs.get .r12, out.regs.get .r13] = [r0.1, r1.1, r2.1, r3.1, high.1, BitVec.ofNat 64 high.2.toNat]
  rw [low0, low1, low2, low3, mid4, last5]
  have zero (w : Word) : (0 : Word) + w = w := BitVec.zero_add w
  simp only [Crypto.Poly1305.addWord_result, BitVec.zero_add, zero, high]

end Crypto.Kzg.FrMul.X86_64
