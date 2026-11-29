import Proofs.Keccak256.RISCV64Execution
import Proofs.Keccak256.Sponge
import Proofs.RISCV64.RegisterFrame

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open EthLib.Cryptography.Hash.Keccak

def Op.destination : Op → Option Reg
  | .core (.scalar i) => i.op.destination
  | .core (.sub d ..) | .core (.lui d _) | .core (.jal d _) | .xorImmediate d .. => some d

theorem Op.preserves_register (i : Op) (cpu : CPU) (r : Reg) (saved : i.destination ≠ some r) :
    (i.step cpu).reg r = cpu.reg r := by
  cases i with
  | xorImmediate d _ _ =>
    have different : r ≠ d := by intro eq; subst d; exact saved rfl
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [Op.step, zero, different]
  | core core =>
    cases core with
    | scalar instruction => exact instruction.reg_unchanged cpu r saved
    | sub d _ _ | lui d _ =>
      have different : r ≠ d := by intro eq; subst d; exact saved rfl
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [Op.step, HMACSHA256.RISCV64.Op.step, zero, different]
    | jal d imm =>
      have different : r ≠ d := by intro eq; subst d; exact saved rfl
      change (cpu.put d (cpu.pc + 4#64)).reg r = cpu.reg r
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [zero, different]

theorem runRoundCode_register (code : List Op) (cpu : CPU) (r : Reg)
    (saved : ∀ i ∈ code, i.destination ≠ some r) :
    (runRoundCode code cpu).reg r = cpu.reg r := by
  induction code generalizing cpu with
  | nil => rfl
  | cons i tail ih =>
    change (runRoundCode tail (i.step cpu)).reg r = cpu.reg r
    rw [ih _ (fun op mem => saved op (List.mem_cons_of_mem _ mem))]
    exact i.preserves_register cpu r (saved i (by simp))

theorem runRoundCode_pc (code : List Op) (cpu : CPU) (linear : code.all Op.linear = true) :
    (runRoundCode code cpu).pc = cpu.pc + BitVec.ofNat 64 (code.map Op.width).sum := by
  induction code generalizing cpu with
  | nil => simp [runRoundCode]
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at linear
    change (runRoundCode tail (i.step cpu)).pc = _
    rw [ih _ linear.2, i.linear_pc linear.1 cpu, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

def finishRound : List Op :=
  [.core (.scalar ⟨.addi 17#5 17#5 8#64, 2⟩),
   .core (.scalar ⟨.addi 11#5 11#5 (-1 : Addr), 2⟩),
   .core (.scalar ⟨.branch .ne 11#5 0#5 0xfffffffffffffb94#64, 4⟩)]

theorem finishRound_decoded :
    [decodeAt 0x528, decodeAt 0x52a, decodeAt 0x52c] =
      finishRound.map some := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem round_span :
    (roundCode.map (fun code => (code.all Op.linear, (code.map Op.width).sum))).getD (false, 0) =
      (true, 0x468) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem round_counter_saved :
    (roundCode.map fun code => code.all fun instr => decide (instr.destination ≠ some 11#5)).getD false =
      true := by decide +kernel

private theorem updatedPC_reg (s : CPU) (pc : Addr) (r : Reg) :
    ({ s with pc := pc } : CPU).reg r = s.reg r := by
  cases s
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem finish_round (base : Addr) (cpu : CPU) (rounds : Nat)
    (pc : cpu.pc = base + 0x528#64) (counter : cpu.reg 11#5 = BitVec.ofNat 64 rounds)
    (nonempty : 0 < rounds) (limit : rounds ≤ 24) :
    let next := runRoundCode finishRound cpu
    next.pc = base + (if rounds = 1 then 0x530 else 0xc0) ∧
    next.reg 11#5 = BitVec.ofNat 64 (rounds - 1) ∧
    next.reg 17#5 = cpu.reg 17#5 + 8#64 ∧
    next.reg 2#5 = cpu.reg 2#5 ∧ next.mem = cpu.mem := by
  have decremented : BitVec.ofNat 64 rounds + (-1 : Addr) = BitVec.ofNat 64 (rounds - 1) := by
    rw [show BitVec.ofNat 64 rounds + (-1 : Addr) = BitVec.ofNat 64 rounds - 1#64 by
      simp [BitVec.sub_eq_add_neg]]
    exact BitVec.ofNat_sub_ofNat_of_le (w := 64) _ _ (by decide) (by omega)
  have terminal :
      (BitVec.ofNat 64 (rounds - 1) == 0#64) = decide (rounds = 1) := by
    have fits : rounds - 1 < 2^64 := by omega
    by_cases last : rounds = 1
    · subst rounds; rfl
    · have nonzero : BitVec.ofNat 64 (rounds - 1) ≠ 0#64 := by
        intro eq
        have number := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at number
        change rounds - 1 = 0 at number
        omega
      simp [last, nonzero]
  let current := (((cpu.advance 2).put 17#5 (cpu.reg 17#5 + 8#64)).advance 2).put
    11#5 (BitVec.ofNat 64 (rounds - 1))
  let first := (cpu.advance 2).put 17#5 (cpu.reg 17#5 + 8#64)
  let raw := (first.advance 2).put 11#5 (first.reg 11#5 + (-1 : Addr))
  have regsCounter : current.reg 11#5 = BitVec.ofNat 64 (rounds - 1) := by
    simp (config := { decide := true }) [current]
  have regsTable : current.reg 17#5 = cpu.reg 17#5 + 8#64 := by
    simp (config := { decide := true }) [current]
  have regsStack : current.reg 2#5 = cpu.reg 2#5 := by
    simp (config := { decide := true }) [current]
  have branch : (runRoundCode finishRound cpu) =
      if rounds = 1 then current.advance 4 else { current with pc := current.pc + 0xfffffffffffffb94#64 } := by
    have taken : Crypto.RISCV64.Branch.taken .ne (current.reg 11#5) (current.reg 0#5) =
        !decide (rounds = 1) := by
      rw [regsCounter, show current.reg 0#5 = 0#64 from rfl]
      exact congrArg Bool.not terminal
    have firstCounter : first.reg 11#5 = BitVec.ofNat 64 rounds := by
      simp (config := { decide := true }) [first, counter]
    have prep : raw = current := by
      dsimp only [raw, current]
      rw [firstCounter, decremented]
    change (if Crypto.RISCV64.Branch.taken .ne (raw.reg 11#5) (raw.reg 0#5)
      then { raw with pc := raw.pc + 0xfffffffffffffb94#64 } else raw.advance 4) = _
    simp only [prep, taken]
    by_cases last : rounds = 1 <;> simp [last]
  dsimp only
  rw [branch]
  have address : current.pc = base + 0x52c#64 := by
    change cpu.pc + 2#64 + 2#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  by_cases last : rounds = 1
  · rw [if_pos last, if_pos last]
    refine ⟨?_, regsCounter, regsTable, regsStack, rfl⟩
    change current.pc + 4#64 = _
    rw [address, BitVec.add_assoc]
    rfl
  · simp only [if_neg last]
    let jumped : CPU := { current with pc := current.pc + 0xfffffffffffffb94#64 }
    change jumped.pc = base + 0xc0#64 ∧ jumped.reg 11#5 = _ ∧ jumped.reg 17#5 = _ ∧
      jumped.reg 2#5 = _ ∧ jumped.mem = _
    have sameRegisters (r : Reg) : jumped.reg r = current.reg r := updatedPC_reg current _ r
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    · change current.pc + 0xfffffffffffffb94#64 = base + 0xc0#64
      have target : 0x52c#64 + 0xfffffffffffffb94#64 = 0xc0#64 := by decide +kernel
      exact (congrArg (· + 0xfffffffffffffb94#64) address).trans
        ((BitVec.add_assoc _ _ _).trans (congrArg (base + ·) target))
    · rw [sameRegisters]; exact regsCounter
    · rw [sameRegisters]; exact regsTable
    · rw [sameRegisters]; exact regsStack
    · rfl

def permutationCode (roundBody : List Op) : Nat → List Op
  | 0 => []
  | remaining + 1 => (roundBody ++ finishRound) ++ permutationCode roundBody remaining

def stackLanes (frame : Addr) (cpu : CPU) : State :=
  ofLanes fun lane => readWord frame cpu (.stack lane)

structure PermutationEntry (base frame table : Addr) (cpu : CPU) (index remaining : Nat) : Prop where
  pc : cpu.pc = base + (if remaining = 0 then 0x530 else 0xc0)
  stack : cpu.reg 2#5 = frame
  constants : cpu.reg 17#5 = wordAddress table index
  counter : cpu.reg 11#5 = BitVec.ofNat 64 remaining
  tableWords : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress table i.val) = RC[i].toBitVec
  tableDisjoint : ∀ i : Fin ROUNDS, ∀ j : Fin 8, OutsideFrameWords frame
    (wordAddress table i.val + BitVec.ofNat 64 j.val)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem permutation_fragments :
    (roundCode.map (checkFragment 0xc0)).getD false = true ∧
      checkFragment 0x528 finishRound = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem permutation_step {base frame table : Addr} {code : List Op}
    (identified : roundCode = some code) (remaining index : Nat) (cpu : CPU)
    (bound : index + (remaining + 1) ≤ ROUNDS)
    (entry : PermutationEntry base frame table cpu index (remaining + 1)) :
    let out := runRoundCode (code ++ finishRound) cpu
    stackLanes frame out = round (⟨index, by omega⟩ : Fin ROUNDS) (stackLanes frame cpu) ∧
      PermutationEntry base frame table out (index + 1) remaining ∧
      (∀ p, OutsideFrameWords frame p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (code ++ finishRound) := by
  have valid : index < ROUNDS := by omega
  let roundIndex : Fin ROUNDS := ⟨index, valid⟩
  let pointer := wordAddress table index
  have ready : RoundTable cpu frame pointer RC[roundIndex] :=
    ⟨entry.stack, entry.constants, entry.tableWords roundIndex, entry.tableDisjoint roundIndex⟩
  obtain ⟨actual, matched, after, words, preserved⟩ := native_round cpu frame pointer roundIndex ready
  have same : actual = code := Option.some.inj (matched.symm.trans identified)
  subst actual
  let middle := runRoundCode code cpu
  let next := runRoundCode finishRound middle
  have span := round_span
  rw [identified] at span
  have shape : code.all Op.linear = true ∧ (code.map Op.width).sum = 0x468 := Prod.mk.inj span
  have further : middle.pc = base + 0x528#64 := by
    rw [show middle.pc = (runRoundCode code cpu).pc from rfl, runRoundCode_pc _ _ shape.1,
      shape.2, entry.pc, if_neg (Nat.succ_ne_zero _), BitVec.add_assoc]
    rfl
  have counterSaved := round_counter_saved
  rw [identified] at counterSaved
  have count : middle.reg 11#5 = BitVec.ofNat 64 (remaining + 1) := by
    change (runRoundCode code cpu).reg 11#5 = _
    rw [runRoundCode_register _ _ _ (fun op mem => of_decide_eq_true (List.all_eq_true.mp counterSaved op mem))]
    exact entry.counter
  obtain ⟨pc, decremented, tableInc, stackSame, memory⟩ :=
    finish_round base middle (remaining + 1) further count (by omega) (by
      change index + (remaining + 1) ≤ 24 at bound
      omega)
  have frameProof (p : Addr) (outside : OutsideFrameWords frame p) :
      next.mem.cells p = cpu.mem.cells p := by
    change (runRoundCode finishRound middle).mem.cells p = _
    rw [memory]
    exact preserved p outside
  have nextEntry : PermutationEntry base frame table next (index + 1) remaining := by
    refine ⟨?_, stackSame.trans after.stack, ?_, ?_, ?_, entry.tableDisjoint⟩
    · simpa [show remaining + 1 = 1 ↔ remaining = 0 by omega] using pc
    · change (runRoundCode finishRound middle).reg 17#5 = _
      rw [tableInc, after.pointerAt]
      simp [pointer, wordAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · simpa using decremented
    · intro i
      rw [← entry.tableWords i]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      exact frameProof _ (entry.tableDisjoint i j)
  have closed := permutation_fragments.1
  rw [identified] at closed
  have body : AddressPath base cpu code := fragment_path closed
    (by simpa only [if_neg (Nat.succ_ne_zero _)] using entry.pc)
  have latch : AddressPath base middle finishRound := fragment_path permutation_fragments.2 further
  have laneStep : stackLanes frame next = round roundIndex (stackLanes frame cpu) := by
    unfold stackLanes
    rw [show (fun lane => readWord frame next (.stack lane)) =
        (fun lane => readWord frame middle (.stack lane)) from by
      funext lane
      simp only [readWord, show next.mem = middle.mem from memory]]
    exact words
  simpa only [runRoundCode_append] using And.intro laneStep
    (And.intro nextEntry (And.intro frameProof (body.append latch)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem run_permutation {base frame table : Addr} {code : List Op}
    (identified : roundCode = some code) (remaining index : Nat) (cpu : CPU)
    (bound : index + remaining ≤ ROUNDS) (entry : PermutationEntry base frame table cpu index remaining) :
    let out := runRoundCode (permutationCode code remaining) cpu
    stackLanes frame out = roundLoop remaining index (stackLanes frame cpu) ∧
      PermutationEntry base frame table out (index + remaining) 0 ∧
      (∀ p, OutsideFrameWords frame p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (permutationCode code remaining) := by
  induction remaining generalizing index cpu with
  | zero =>
    refine ⟨rfl, ?_, fun _ _ => rfl, .nil cpu⟩
    simpa [permutationCode, runRoundCode] using entry
  | succ remaining ih =>
    let next := runRoundCode (code ++ finishRound) cpu
    obtain ⟨current, nextEntry, frameProof, head⟩ := permutation_step identified remaining index cpu bound entry
    obtain ⟨final, finished, frameUnchanged, future⟩ := ih (index + 1) next (by omega) nextEntry
    rw [permutationCode, runRoundCode_append]
    refine ⟨?_, ?_, fun p outside => (frameUnchanged p outside).trans (frameProof p outside), head.append future⟩
    · rw [final, current]
      simp [roundLoop, show index < ROUNDS by omega]
    · simpa only [Nat.add_assoc, Nat.add_comm 1 remaining] using finished

end Crypto.Keccak256.RISCV64
