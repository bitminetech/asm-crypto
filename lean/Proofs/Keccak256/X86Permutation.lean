import Proofs.Keccak256.X86RoundBody
import Proofs.Keccak256.Sponge
import Proofs.Keccak256.X86Path
import Mathlib.Tactic.IntervalCases

namespace Crypto.Keccak256.X86_64

open X86
open EthLib.Cryptography.Hash.Keccak
open Crypto.X86_64 (byteView byteView_read64)

def finishRound : List Instr :=
  [⟨.bin .add .q (.reg .rsi) (.imm 8#64), 4⟩,
   ⟨.un .dec .d (.reg .rcx), 2⟩,
   ⟨.jcc .ne 0xfffffffffffffa45#64, 6⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem finishRound_decoded :
    [0x6a4, 0x6a8, 0x6aa].map decodeAt = finishRound.map some := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem round_span : (roundCode.map fun code => (code.map Instr.len).sum).getD 0 = 0x5af := by
  decide +kernel

private theorem counter_values (n : Nat) (small : n < 24) :
    let initial := BitVec.ofNat 64 (n + 1)
    Value.trunc .d initial = initial ∧
      Flags.subResult .d initial 1#64 = BitVec.ofNat 64 n ∧
      Value.trunc .d (BitVec.ofNat 64 n) = BitVec.ofNat 64 n ∧
      ((BitVec.ofNat 64 n == 0#64) = decide (n = 0)) := by
  interval_cases n <;> decide +kernel

private theorem full_size (value : Val) : Value.trunc .q value = value := by
  change value &&& (BitVec.allOnes 64) = value
  exact BitVec.and_allOnes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem finish_round (base : Val) (cpu : Cpu) (remaining : Nat)
    (pc : cpu.rip = base + 0x6a4#64) (running : cpu.stopped = false)
    (counter : cpu.regs.get .rcx = BitVec.ofNat 64 (remaining + 1))
    (fits : remaining < 24) (target : canonical (base + 0xf5#64) = true) :
    let out := runRoundCode finishRound cpu
    out.rip = base + (if remaining = 0 then 0x6b0 else 0xf5) ∧
    out.stopped = false ∧ out.regs.get .rsp = cpu.regs.get .rsp ∧ out.mem = cpu.mem ∧
    out.regs.get .rcx = BitVec.ofNat 64 remaining ∧
    out.regs.get .rsi = cpu.regs.get .rsi + 8#64 ∧ out.flags.df = cpu.flags.df := by
  let pointer := cpu.regs.get .rsi + 8#64
  let mid : Cpu := { cpu with
    regs := cpu.regs.set .rsi pointer
    flags := Flags.add .q (cpu.regs.get .rsi) 8#64 cpu.flags
    rip := cpu.rip + 4#64 }
  let initial := BitVec.ofNat 64 (remaining + 1)
  let decrementFlags := Flags.dec .d initial mid.flags
  let updated := BitVec.ofNat 64 remaining
  let next : Cpu := { mid with
    regs := mid.regs.set .rcx updated
    flags := decrementFlags
    rip := mid.rip + 2#64 }
  obtain ⟨inputWidth, dec, outputWidth, zf⟩ := counter_values remaining fits
  have moved : X86.step finishRound[0] cpu = mid := by
    simp [finishRound, X86.step, running, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult, full_size, mid, pointer]
  have decremented : X86.step finishRound[1] mid = next := by
    have kept : mid.regs.get .rcx = initial := by
      simp (config := { decide := true }) [mid, Regs.get_set_ne, counter, initial]
    simp only [finishRound, List.getElem_cons_succ, List.getElem_cons_zero, X86.step]
    simp [show mid.stopped = false from running, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
      kept, inputWidth, dec, outputWidth, Cpu.setFlags, Cpu.setRip, Value.writeView, next, decrementFlags,
      initial, updated]
  have zero : next.flags.zf = decide (remaining = 0) := by
    change (Flags.dec .d initial mid.flags).zf = _
    simp only [Flags.dec, Flags.sub, Flags.fromResult]
    simp [dec, Value.isZero, outputWidth, zf, initial]
  have nextPc : next.rip = base + 0x6aa#64 := by
    change cpu.rip + 4#64 + 2#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have back : next.rip + 6#64 + 0xfffffffffffffa45#64 = base + 0xf5#64 := by
    rw [nextPc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have branch : X86.step finishRound[2] next =
      next.setRip (base + (if remaining = 0 then 0x6b0 else 0xf5)) := by
    by_cases last : remaining = 0
    · simp [finishRound, X86.step, show next.stopped = false from running, Cc.eval, zero, last,
        nextPc, BitVec.add_assoc]
    · simp [finishRound, X86.step, show next.stopped = false from running, Cc.eval, zero, last,
        Cpu.setRipChecked, back, target, Cpu.setRip]
  have executed : runRoundCode finishRound cpu =
      next.setRip (base + (if remaining = 0 then 0x6b0 else 0xf5)) := by
    have sequence : runRoundCode finishRound cpu =
        X86.step finishRound[2] (X86.step finishRound[1] (X86.step finishRound[0] cpu)) := rfl
    rw [sequence, moved, decremented, branch]
  dsimp only
  rw [executed]
  refine ⟨rfl, running, ?_, rfl, ?_, ?_, rfl⟩
  all_goals simp (config := { decide := true }) [next, mid, updated, pointer, Regs.get_set_ne]

def permutationCode (code : List Instr) : Nat → List Instr
  | 0 => []
  | n + 1 => (code ++ finishRound) ++ permutationCode code n

def lanes (frame : Val) (cpu : Cpu) : State :=
  ofLanes fun lane => readWord frame cpu (.stack lane)

structure PermutationEntry (base frame table : Val) (cpu : Cpu) (index remaining : Nat) : Prop where
  pc : cpu.rip = base + (if remaining = 0 then 0x6b0 else 0xf5)
  running : cpu.stopped = false
  stack : cpu.regs.get .rsp = frame
  pointer : cpu.regs.get .rsi = wordAddress table index
  counter : cpu.regs.get .rcx = BitVec.ofNat 64 remaining
  constants : ∀ i : Fin ROUNDS, cpu.mem.readSize .q (wordAddress table i.val) = RC[i].toBitVec
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8,
    OutsideFrameWords frame (wordAddress table i.val + BitVec.ofNat 64 k.val)

private theorem runRoundCode_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 65000000 in
theorem permutation_fragments :
    (roundCode.map (checkFragment 0xf5)).getD false = true ∧
      checkFragment 0x6a4 finishRound = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem permutation_step {base frame table : Val} {code : List Instr}
    (identified : roundCode = some code) (target : canonical (base + 0xf5#64) = true)
    (remaining index : Nat) (cpu : Cpu)
    (bound : index + (remaining + 1) ≤ ROUNDS)
    (entry : PermutationEntry base frame table cpu index (remaining + 1)) :
    let out := runRoundCode (code ++ finishRound) cpu
    lanes frame out = round (⟨index, by omega⟩ : Fin ROUNDS) (lanes frame cpu) ∧
      PermutationEntry base frame table out (index + 1) remaining ∧
      out.flags.df = cpu.flags.df ∧
      (∀ p, OutsideFrameWords frame p → out.mem.read p = cpu.mem.read p) ∧
      AddressPath base cpu (code ++ finishRound) := by
  have valid : index < ROUNDS := by omega
  let i : Fin ROUNDS := ⟨index, valid⟩
  let pointer := wordAddress table index
  let timer := BitVec.ofNat 64 (remaining + 1)
  have roundReady : RoundEntry cpu frame pointer timer RC[i] :=
    ⟨entry.stack, entry.pointer, entry.counter, entry.running, entry.constants i, entry.tableOutside i⟩
  obtain ⟨actual, sameCode, after, nextPc, roundDf, frameMem, words⟩ :=
    native_round cpu frame pointer timer i roundReady
  have same := Option.some.inj (sameCode.symm.trans identified)
  subst actual
  let mid := runRoundCode code cpu
  let next := runRoundCode finishRound mid
  have span := round_span
  rw [identified] at span
  change (code.map Instr.len).sum = 0x5af at span
  have atBranch : mid.rip = base + 0x6a4#64 := by
    rw [show mid.rip = (runRoundCode code cpu).rip from rfl, nextPc, entry.pc,
      if_neg (Nat.succ_ne_zero _), span, BitVec.add_assoc]
    rfl
  obtain ⟨pc, running, stack, memory, counter, plus, latchDf⟩ :=
    finish_round base mid remaining atBranch after.running after.counter
      (by change index + (remaining + 1) ≤ 24 at bound; omega) target
  have unchanged (p : Val) (outside : OutsideFrameWords frame p) : next.mem.read p = cpu.mem.read p := by
    change (runRoundCode finishRound mid).mem.read p = _
    rw [memory]
    exact frameMem p outside
  have later : PermutationEntry base frame table next (index + 1) remaining := by
    refine ⟨pc, running, stack.trans after.stack, ?_, counter, ?_, entry.tableOutside⟩
    · change (runRoundCode finishRound mid).regs.get .rsi = _
      rw [plus, after.table]
      simp [pointer, wordAddress, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · intro j
      rw [← entry.constants j, byteView_read64, byteView_read64]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro k
      exact congrArg (fun b => some (none, b)) (unchanged _ (entry.tableOutside j k))
  have fragment := permutation_fragments.1
  rw [identified] at fragment
  have body : AddressPath base cpu code := fragment_path fragment
    (by simpa only [if_neg (Nat.succ_ne_zero _)] using entry.pc)
    (by simpa [Cpu.stopped] using after.running)
  have latch : AddressPath base mid finishRound := fragment_path permutation_fragments.2 atBranch
    (by simpa [Cpu.stopped] using running)
  have computed : lanes frame next = round i (lanes frame cpu) := by
    unfold lanes
    rw [show (fun lane => readWord frame next (.stack lane)) =
        (fun lane => readWord frame mid (.stack lane)) from by
      funext lane
      simp only [readWord, show next.mem = mid.mem from memory]]
    exact words
  simpa only [runRoundCode_append] using And.intro computed
    (And.intro later (And.intro (latchDf.trans roundDf) (And.intro unchanged (body.append latch))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem run_permutation {base frame table : Val} {code : List Instr}
    (identified : roundCode = some code) (target : canonical (base + 0xf5#64) = true)
    (remaining index : Nat) (cpu : Cpu)
    (bound : index + remaining ≤ ROUNDS) (entry : PermutationEntry base frame table cpu index remaining) :
    let out := runRoundCode (permutationCode code remaining) cpu
    lanes frame out = roundLoop remaining index (lanes frame cpu) ∧
      PermutationEntry base frame table out (index + remaining) 0 ∧
      out.flags.df = cpu.flags.df ∧
      (∀ p, OutsideFrameWords frame p → out.mem.read p = cpu.mem.read p) ∧
      AddressPath base cpu (permutationCode code remaining) := by
  induction remaining generalizing index cpu with
  | zero =>
    refine ⟨rfl, ?_, rfl, fun _ _ => rfl, .nil cpu⟩
    simpa [permutationCode, runRoundCode] using entry
  | succ remaining ih =>
    let next := runRoundCode (code ++ finishRound) cpu
    obtain ⟨current, entry', beforeDf, unchanged, head⟩ :=
      permutation_step identified target remaining index cpu bound entry
    obtain ⟨result, done, df, keeps, suffix⟩ := ih (index + 1) next (by omega) entry'
    rw [permutationCode, runRoundCode_append]
    refine ⟨?_, ?_, df.trans beforeDf,
      fun p external => (keeps p external).trans (unchanged p external), head.append suffix⟩
    · rw [result, current]
      simp [roundLoop, show index < ROUNDS by omega]
    · simpa only [Nat.add_assoc, Nat.add_comm 1 remaining] using done

end Crypto.Keccak256.X86_64
