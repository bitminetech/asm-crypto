import Proofs.Keccak256.X86DataGrants

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLib.Cryptography.Hash.Keccak

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

theorem native_round_granted {authority : Authority} {code : List Instr} (identified : roundCode = some code)
    {cpu : Cpu} {frame table timer : Val} (i : Fin ROUNDS) (entry : RoundEntry cpu frame table timer RC[i])
    (read : ReadWords authority frame 50) (write : WriteWords authority frame 50)
    (constant : AllowedData authority ⟨false, table, 8⟩) : DataGranted authority code cpu := by
  obtain ⟨commands, computed, _⟩ := round_computes (readWord frame cpu) i
  have checks := checkedRound
  rw [computed] at checks
  have forms := round_access_forms
  rw [identified] at forms
  have conversion : code.mapM roundInstruction = some commands := by simpa [roundProgram, identified] using computed
  exact round_grants conversion (Bool.and_eq_true_iff.mp checks).1 forms entry read write constant

private theorem round_latch_granted (authority : Authority) (cpu : Cpu) :
    DataGranted authority finishRound cpu :=
  ⟨fun _ h _ member => by cases h; exact (List.not_mem_nil member).elim,
   fun _ h _ member => by cases h; exact (List.not_mem_nil member).elim,
   fun _ h _ member => by cases h; exact (List.not_mem_nil member).elim, trivial⟩

theorem permutation_granted {base frame table : Val} {code : List Instr} (identified : roundCode = some code)
    (target : canonical (base + 0xf5#64) = true) (authority : Authority)
    (cpu : Cpu) (remaining index : Nat) (bound : index + remaining ≤ ROUNDS)
    (entry : PermutationEntry base frame table cpu index remaining)
    (read : ReadWords authority frame 50) (write : WriteWords authority frame 50)
    (constants : ReadWords authority table ROUNDS) :
    DataGranted authority (permutationCode code remaining) cpu := by
  induction remaining generalizing cpu index with
  | zero => trivial
  | succ remaining ih =>
    have inside : index < ROUNDS := by omega
    let i : Fin ROUNDS := ⟨index, inside⟩
    have ready : RoundEntry cpu frame (wordAddress table index) (BitVec.ofNat 64 (remaining + 1)) RC[i] :=
      ⟨entry.stack, entry.pointer, entry.counter, entry.running, entry.constants i, entry.tableOutside i⟩
    have round := native_round_granted identified i ready read write (constants index inside)
    obtain ⟨_, next, _, _, _⟩ := permutation_step identified target remaining index cpu bound entry
    rw [permutationCode, data_granted_append, data_granted_append]
    exact ⟨⟨round, round_latch_granted _ _⟩, ih _ (index + 1) (by omega) next⟩

private theorem absorb_load (s : Cpu) (live : s.ms = none) :
    X86.step absorbBody[0] s =
      { s with regs := s.regs.set .rax (s.mem.readSize .q (absorbInput s)), rip := s.rip + 4#64 } := by
  simp [absorbBody, indexed, absorbInput, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc, show Size.q.mask = BitVec.allOnes 64 from rfl]

private theorem indexed_word (s : Cpu) (r : GPR) (n : Nat) (index : s.regs.get .rcx = BitVec.ofNat 64 n)
    (nr : Val) : (indexed r).addr s nr = wordAddress (s.regs.get r) n := by
  simp [indexed, Ea.addr, Ea.offset, Scale.toVal, wordAddress, index, BitVec.ofNat_mul, BitVec.mul_comm]

private theorem absorb_cycle_granted (authority : Authority) (s : Cpu) (n : Nat) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 n)
    (input : AllowedData authority ⟨false, wordAddress (s.regs.get .rsi) n, 8⟩)
    (read : AllowedData authority ⟨false, wordAddress (s.regs.get .rsp) n, 8⟩)
    (write : AllowedData authority ⟨true, wordAddress (s.regs.get .rsp) n, 8⟩) :
    DataGranted authority absorbCycle s := by
  let loaded := X86.step absorbBody[0] s
  have obsLoad : localAccesses s absorbBody[0] = some [⟨false, wordAddress (s.regs.get .rsi) n, 8⟩] := by
    change some [(⟨false, (indexed .rsi).addr s (s.rip + 4#64), 8⟩ : DataAccess)] = _
    rw [indexed_word s _ n index]
  have midIndex : loaded.regs.get .rcx = BitVec.ofNat 64 n := by
    dsimp only [loaded]
    rw [absorb_load s live]
    simpa (config := {decide := true}) [Regs.get_set_ne] using index
  have midStack : loaded.regs.get .rsp = s.regs.get .rsp := by
    dsimp only [loaded]
    rw [absorb_load s live]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have obsMix : localAccesses loaded absorbBody[1] = some [
      ⟨false, wordAddress (s.regs.get .rsp) n, 8⟩, ⟨true, wordAddress (s.regs.get .rsp) n, 8⟩] := by
    change some [(⟨false, (indexed .rsp).addr loaded (loaded.rip + 4#64), 8⟩ : DataAccess),
      ⟨true, (indexed .rsp).addr loaded (loaded.rip + 4#64), 8⟩] = _
    rw [indexed_word loaded _ n midIndex, midStack]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro accesses eq a member
    change localAccesses s absorbBody[0] = some accesses at eq
    rw [obsLoad] at eq
    simp only [Option.some.injEq] at eq
    subst accesses
    have atInput := List.mem_singleton.mp member
    subst a
    exact input
  · intro accesses eq a member
    change localAccesses loaded absorbBody[1] = some accesses at eq
    rw [obsMix] at eq
    simp only [Option.some.injEq] at eq
    subst accesses
    rcases List.mem_cons.mp member with rfl | still
    · exact read
    · have atWrite := List.mem_singleton.mp still
      subst a
      exact write
  all_goals intro _ eq _ member; cases eq; exact (List.not_mem_nil member).elim

theorem absorb_granted {base : Val} (authority : Authority) (cpu : Cpu) (pc : cpu.rip = base + 0xbf#64)
    (index : cpu.regs.get .rcx = 0#64) (live : cpu.ms = none)
    (target : canonical (base + 0xbf#64) = true)
    (separated : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (cpu.regs.get .rsi) i + BitVec.ofNat 64 k.val - cpu.regs.get .rsp).toNat)
    (input : ReadWords authority (cpu.regs.get .rsi) 17) (read : ReadWords authority (cpu.regs.get .rsp) 17)
    (write : WriteWords authority (cpu.regs.get .rsp) 17) (n : Nat) (within : n ≤ 17) :
    DataGranted authority (absorbPrefix n) cpu := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let mid := runRoundCode (absorbPrefix n) cpu
    have current : Absorbed base cpu mid n := absorb_prefix base cpu pc index live target separated n (by omega)
    have grant := absorb_cycle_granted authority mid n current.live current.index
      (by rw [current.source]; exact input n (by omega)) (by rw [current.stack]; exact read n (by omega))
      (by rw [current.stack]; exact write n (by omega))
    rw [absorbPrefix, data_granted_append]
    exact ⟨ih (by omega), grant⟩

private theorem after_block_granted (authority : Authority) (s : Cpu)
    (read : AllowedData authority ⟨false, wordAddress (s.regs.get .rsp) 52, 8⟩) :
    DataGranted authority afterBlock s := by
  refine ⟨?_, ?_, trivial⟩
  · intro accesses eq access member
    change localAccesses s afterBlock[0] = some accesses at eq
    have observes : localAccesses s afterBlock[0] = some [⟨false, wordAddress (s.regs.get .rsp) 52, 8⟩] := by
      simp [afterBlock, localAccesses, dataAccesses, operandAccess, wordAddress, Ea.addr, Ea.offset]
    rw [observes] at eq
    simp only [Option.some.injEq] at eq
    subst accesses
    have same := List.mem_singleton.mp member
    subst access
    exact read
  · intro _ eq _ member
    cases eq
    exact (List.not_mem_nil member).elim

set_option maxRecDepth 8192 in
private theorem prepare_granted (authority : Authority) (s : Cpu) (live : s.ms = none)
    (read : ReadWords authority (s.regs.get .rsp) 62)
    (write : WriteWords authority (s.regs.get .rsp) 62) :
    DataGranted authority preparePermutation s := by
  have add := add_reg_imm s .rsi 136#64 7 live
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ eq _ member
    cases eq
    exact (List.not_mem_nil member).elim
  · intro accesses eq a member
    change localAccesses (X86.step preparePermutation[0] s) preparePermutation[1] = some accesses at eq
    have address : (X86.step preparePermutation[0] s).regs.get .rsp = s.regs.get .rsp := by
      rw [show preparePermutation[0] = ⟨.bin .add .q (.reg .rsi) (.imm 136#64), 7⟩ from rfl, add]
      simp (config := { decide := true }) [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne]
    have observed : localAccesses (X86.step preparePermutation[0] s) preparePermutation[1] =
        some [⟨true, wordAddress ((X86.step preparePermutation[0] s).regs.get .rsp) 50, 8⟩] := by
      simp [preparePermutation, localAccesses, dataAccesses, operandAccess, wordAddress, Ea.addr, Ea.offset]
    rw [observed] at eq
    rw [address] at eq
    simp only [Option.some.injEq] at eq
    subst accesses
    have same := List.mem_singleton.mp member
    subst a
    exact write 50 (by decide)
  · intro accesses eq a member
    let first := X86.step preparePermutation[0] s
    let second := X86.step preparePermutation[1] first
    change localAccesses second preparePermutation[2] = some accesses at eq
    have still : first.regs.get .rsp = s.regs.get .rsp := by
      change (X86.step preparePermutation[0] s).regs.get .rsp = _
      rw [show preparePermutation[0] = ⟨.bin .add .q (.reg .rsi) (.imm 136#64), 7⟩ from rfl, add]
      simp (config := { decide := true }) [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne]
    have sameStack : second.regs.get .rsp = first.regs.get .rsp := by
      unfold second
      by_cases stop : first.stopped = true
      · rw [X86.step_stopped _ _ stop]
      · have go := Bool.eq_false_iff.mpr stop
        simp [preparePermutation, X86.step, go, wellFormed2, Operand.isMem,
          Cpu.writeOperand, Cpu.writeMem, Cpu.setRip]
    have observed : localAccesses second preparePermutation[2] =
        some [⟨false, wordAddress (second.regs.get .rsp) 51, 8⟩,
          ⟨true, wordAddress (second.regs.get .rsp) 51, 8⟩] := by
      simp [preparePermutation, localAccesses, dataAccesses, operandAccess, wordAddress, Ea.addr, Ea.offset]
    rw [observed] at eq
    rw [sameStack, still] at eq
    simp only [Option.some.injEq] at eq
    subst accesses
    rcases List.mem_cons.mp member with rfl | other
    · exact read 51 (by decide)
    · have same := List.mem_singleton.mp other
      subst a
      exact write 51 (by decide)
  all_goals intro _ eq _ member; cases eq; exact (List.not_mem_nil member).elim

set_option maxRecDepth 8192 in
theorem block_granted {base : Val} {code : List Instr} (identified : roundCode = some code)
    (authority : Authority) (s : Cpu) (block : Nat → UInt64) (entry : BlockEntry base s block)
    (payload : ReadWords authority (s.regs.get .rsi) 17)
    (read : ReadWords authority (s.regs.get .rsp) 62) (write : WriteWords authority (s.regs.get .rsp) 62)
    (constants : ReadWords authority (base + 0x700#64) ROUNDS) :
    DataGranted authority (blockCode code) s := by
  obtain ⟨_, _, stages⟩ := run_block identified s block entry
  have apart (i : Nat) (hi : i < 17) (j : Fin 8) :
      136 ≤ (wordAddress ((absorbStart s).regs.get .rsi) i + BitVec.ofNat 64 j.val -
        (absorbStart s).regs.get .rsp).toNat := by
    rw [stages.absorbSource, stages.absorbStack]
    exact entry.separated i hi j
  have absorb := absorb_granted authority (absorbStart s) stages.absorbPC stages.absorbCount stages.absorbLive
    entry.absorbTarget apart (by rw [stages.absorbSource]; exact payload)
    (by rw [stages.absorbStack]; exact fun i h => read i (by omega))
    (by rw [stages.absorbStack]; exact fun i h => write i (by omega)) 17 (by decide)
  have safe := absorb_prefix base (absorbStart s) stages.absorbPC stages.absorbCount stages.absorbLive
    entry.absorbTarget apart 17 (by decide)
  have prepare := prepare_granted authority (afterAbsorb s) safe.live
    (stages.absorbedStack.symm ▸ read) (stages.absorbedStack.symm ▸ write)
  have rounds := permutation_granted identified entry.roundTarget authority (permutationStart s) 24 0 (by decide)
    stages.ready (fun i fit => read i (by omega)) (fun i fit => write i (by omega)) constants
  obtain ⟨_, final, _, _, _⟩ := run_permutation identified entry.roundTarget 24 0 (permutationStart s) (by decide) stages.ready
  have result := after_block_granted authority (runRoundCode (permutationCode code 24) (permutationStart s))
    (final.stack.symm ▸ read 52 (by decide))
  unfold blockCode
  simp only [data_granted_append, run_append]
  change (((DataGranted authority [absorbSetup] s ∧ DataGranted authority (absorbPrefix 17) (absorbStart s)) ∧
    DataGranted authority preparePermutation (afterAbsorb s)) ∧
    DataGranted authority (permutationCode code 24) (permutationStart s)) ∧ _
  have head : DataGranted authority [absorbSetup] s := by
    refine ⟨?_, trivial⟩
    intro _ eq _ member
    cases eq
    exact (List.not_mem_nil member).elim
  exact ⟨⟨⟨⟨head, absorb⟩, prepare⟩, rounds⟩, result⟩

end Crypto.Keccak256.X86_64
