import Proofs.Keccak256.X86StageGrants

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HKDFSHA256.X86_64 (store_reg)
open Crypto.X86_64 (Event AccessForm operandAccess accessForms dataAccesses)
open Crypto.HMACSHA256.X86_64 (localAccesses storeSteps storeWord copySteps copyByte copySteps_prefix)
open EthLib.Cryptography.Hash.Keccak

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, cpu => (cpu.rip, i, (localAccesses cpu i).getD []) :: observations rest (X86.step i cpu)

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (runRoundCode a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observations, ih]; rfl

theorem Execution.observations_eq {base : Val} {authority : Crypto.Baseline.Authority} {s out : Cpu}
    {code : List Instr} {events : List Event} (run : Execution base authority s code events out) :
    events = observations code s := by
  induction run with
  | nil => rfl
  | step _ _ access _ _ ih => simp only [observations, access, Option.getD_some, ih]

def fixedOperands (i : Instr) : Bool :=
  match i.op with
  | .repstrop .. | .cmov .. => false
  | _ => true

private def operandArity : Operand → Nat
  | .mem _ => 1
  | _ => 0

private theorem operand_arity (s : Cpu) (nr : Val) (write : Bool) (size : Size) (operand : Operand) :
    (operandAccess s nr write size operand).length = operandArity operand := by
  cases operand <;> rfl

private theorem operand_count (i : Instr) (s t : Cpu) (fixed : fixedOperands i = true) :
    ((localAccesses s i).getD []).length = ((localAccesses t i).getD []).length := by
  rcases i with ⟨op, len⟩
  cases op <;> simp only [fixedOperands, Bool.false_eq_true] at fixed
  all_goals try rfl
  case mov => simp [localAccesses, dataAccesses, operand_arity]
  case movx => simp [localAccesses, dataAccesses, operand_arity]
  case bin kind size dest src => cases kind <;> simp [localAccesses, dataAccesses, operand_arity]
  case rot => simp [localAccesses, dataAccesses, operand_arity]
  case shift => simp [localAccesses, dataAccesses, operand_arity]
  case un => simp [localAccesses, dataAccesses, operand_arity]
  case push size src => cases size <;> cases src <;> rfl
  case pop size dest => cases size <;> cases dest <;> rfl
  case call target => cases target <;> rfl
  case jmp target => cases target <;> rfl

def linearPrefix : List Instr → Bool
  | [] => true
  | i :: tail => fixedOperands i && (tail.isEmpty || sequential i.op) && linearPrefix tail

set_option maxRecDepth 8192 in
theorem linear_observations (code : List Instr) (s t : Cpu) (linear : linearPrefix code = true)
    (pc : s.rip = t.rip) (left : (runRoundCode code s).ms = none) (right : (runRoundCode code t).ms = none)
    (data : dataTrace code s = dataTrace code t) : observations code s = observations code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons i rest ih =>
    have firstCheck : fixedOperands i = true := ((Bool.and_eq_true_iff.mp linear).1 |> Bool.and_eq_true_iff.mp).1
    change (localAccesses s i).getD [] ++ dataTrace rest (X86.step i s) =
      (localAccesses t i).getD [] ++ dataTrace rest (X86.step i t) at data
    obtain ⟨head, later⟩ := List.append_inj data (operand_count i s t firstCheck)
    have event : (s.rip, i, (localAccesses s i).getD []) = (t.rip, i, (localAccesses t i).getD []) := by rw [pc, head]
    cases rest with
    | nil => exact congrArg (fun e => [e]) event
    | cons next tail =>
      change (fixedOperands i && sequential i.op && linearPrefix (next :: tail)) = true at linear
      have checks := Bool.and_eq_true_iff.mp linear
      have nonbranch := (Bool.and_eq_true_iff.mp checks.1).2
      have continued := checks.2
      have nextS := run_live_before (next :: tail) (X86.step i s) left
      have nextT := run_live_before (next :: tail) (X86.step i t) right
      have equalPC : (X86.step i s).rip = (X86.step i t).rip := by
        rw [sequential_pc i s nonbranch nextS, sequential_pc i t nonbranch nextT, pc]
      exact congrArg₂ List.cons event (ih _ _ continued equalPC left right later)

private theorem round_data_public {i : Instr} {command : Assignment} {s t : Cpu}
    (decoded : roundInstruction i = some command) (known : ((accessForms i).map (fun a => a.all place)).getD false = true)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (table : s.regs.get .rsi = t.regs.get .rsi) :
    localAccesses s i = localAccesses t i := by
  rw [round_observation decoded s, round_observation decoded t]
  cases atAccess : accessForms i with
  | none => rfl
  | some forms =>
    rw [atAccess] at known
    change forms.all place = true at known
    simp only [Option.map_some, Option.some.injEq]
    apply List.map_congr_left
    intro a member
    exact place_public (List.all_eq_true.mp known a member) stack table _ _

set_option maxRecDepth 8192 in
private theorem rounds_public {code : List Instr} {commands : List Assignment}
    (decoded : code.mapM roundInstruction = some commands) (pointers : commands.all preservesPointers = true)
    (forms : code.all (fun i => ((accessForms i).map (fun a => a.all place)).getD false) = true)
    {s t : Cpu} {frame table timer : Val} {rc : UInt64}
    (left : RoundEntry s frame table timer rc) (right : RoundEntry t frame table timer rc) (pc : s.rip = t.rip) :
    observations code s = observations code t := by
  induction code generalizing commands s t with
  | nil => rfl
  | cons i tail ih =>
    cases head : roundInstruction i with
    | none => simp [List.mapM_cons, head] at decoded
    | some command =>
      cases codeTail : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, head, codeTail] at decoded
      | some later =>
        have shape : command :: later = commands := by simpa [List.mapM_cons, head, codeTail, pure] using decoded
        subst commands
        simp only [List.all_cons, Bool.and_eq_true] at pointers forms
        have agrees := round_data_public head forms.1 (left.stack.trans right.stack.symm)
          (left.table.trans right.table.symm)
        obtain ⟨l, ls⟩ := left.next head pointers.1
        obtain ⟨r, rs⟩ := right.next head pointers.1
        have next := ls.rip.trans ((congrArg (· + BitVec.ofNat 64 i.len) pc).trans rs.rip.symm)
        simp only [observations, pc, agrees, ih codeTail pointers.2 forms.2 l r next]

theorem native_round_public {code : List Instr} (identified : roundCode = some code)
    {s t : Cpu} {frame table timer : Val} (i : Fin ROUNDS)
    (left : RoundEntry s frame table timer RC[i]) (right : RoundEntry t frame table timer RC[i])
    (pc : s.rip = t.rip) : observations code s = observations code t := by
  obtain ⟨commands, checked, _⟩ := round_computes (readWord frame s) i
  have pointers := checkedRound
  rw [checked] at pointers
  have forms := round_access_forms
  rw [identified] at forms
  have codeShape : code.mapM roundInstruction = some commands := by simpa [roundProgram, identified] using checked
  exact rounds_public codeShape (Bool.and_eq_true_iff.mp pointers).1 forms left right pc

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

private theorem round_end_pc {code : List Instr} (identified : roundCode = some code)
    {s : Cpu} {frame table timer : Val} (i : Fin ROUNDS)
    (entry : RoundEntry s frame table timer RC[i]) :
    (runRoundCode code s).rip = s.rip + BitVec.ofNat 64 (code.map Instr.len).sum := by
  obtain ⟨actual, same, _, pc, _⟩ := native_round s frame table timer i entry
  have eq := Option.some.inj (same.symm.trans identified)
  subst actual
  exact pc

private theorem round_iteration_public {base frame table : Val} {code : List Instr}
    (identified : roundCode = some code) (remaining index : Nat) (s t : Cpu) (within : index < ROUNDS)
    (left : PermutationEntry base frame table s index (remaining + 1))
    (right : PermutationEntry base frame table t index (remaining + 1))
    (leftLive : (runRoundCode (code ++ finishRound) s).ms = none)
    (rightLive : (runRoundCode (code ++ finishRound) t).ms = none) :
    observations (code ++ finishRound) s = observations (code ++ finishRound) t := by
  let i : Fin ROUNDS := ⟨index, within⟩
  let timer := BitVec.ofNat 64 (remaining + 1)
  let constants := wordAddress table index
  have a : RoundEntry s frame constants timer RC[i] :=
    ⟨left.stack, left.pointer, left.counter, left.running, left.constants i, left.tableOutside i⟩
  have b : RoundEntry t frame constants timer RC[i] :=
    ⟨right.stack, right.pointer, right.counter, right.running, right.constants i, right.tableOutside i⟩
  have pc := left.pc.trans right.pc.symm
  have body := native_round_public identified i a b pc
  have endPC : (runRoundCode code s).rip = (runRoundCode code t).rip := by
    rw [round_end_pc identified i a, round_end_pc identified i b, pc]
  rw [run_append] at leftLive rightLive
  have latch := linear_observations finishRound (runRoundCode code s) (runRoundCode code t)
    (by decide +kernel) endPC leftLive rightLive rfl
  rw [observations_append, observations_append, body, latch]

set_option maxRecDepth 8192 in
theorem permutation_public {base frame table : Val} {code : List Instr}
    (identified : roundCode = some code) (target : canonical (base + 0xf5#64) = true)
    (remaining index : Nat) (s t : Cpu) (bound : index + remaining ≤ ROUNDS)
    (left : PermutationEntry base frame table s index remaining)
    (right : PermutationEntry base frame table t index remaining) :
    observations (permutationCode code remaining) s = observations (permutationCode code remaining) t := by
  induction remaining generalizing s t index with
  | zero => rfl
  | succ remaining ih =>
    obtain ⟨_, l, _, _, _⟩ := permutation_step identified target remaining index s bound left
    obtain ⟨_, r, _, _, _⟩ := permutation_step identified target remaining index t bound right
    have leftLive : (runRoundCode (code ++ finishRound) s).ms = none := by simpa [Cpu.stopped] using l.running
    have rightLive : (runRoundCode (code ++ finishRound) t).ms = none := by simpa [Cpu.stopped] using r.running
    have head := round_iteration_public identified remaining index s t (by omega) left right leftLive rightLive
    have tail := ih (index + 1) _ _ (by omega) l r
    simpa only [permutationCode, observations_append] using congrArg₂ List.append head tail

private theorem absorb_cycle_data (s : Cpu) (n : Nat) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 n) :
    dataTrace absorbCycle s =
      [⟨false, wordAddress (s.regs.get .rsi) n, 8⟩,
       ⟨false, wordAddress (s.regs.get .rsp) n, 8⟩, ⟨true, wordAddress (s.regs.get .rsp) n, 8⟩] := by
  have load : X86.step absorbBody[0] s =
      { s with regs := s.regs.set .rax (s.mem.readSize .q (absorbInput s)), rip := s.rip + 4#64 } := by
    simp [absorbBody, indexed, absorbInput, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, Cpu.setReg, Cpu.setRip,
      Value.writeView]
  change ((localAccesses s absorbBody[0]).getD [] ++
    (localAccesses (X86.step absorbBody[0] s) absorbBody[1]).getD []) = _
  rw [load]
  simp (config := { decide := true }) [absorbBody, localAccesses, dataAccesses, operandAccess, indexed,
    Ea.addr, Ea.offset, index, Scale.toVal, Regs.get_set_ne, wordAddress, BitVec.ofNat_mul, BitVec.mul_comm]

theorem absorbed_public (base : Val) (s t : Cpu)
    (leftPC : s.rip = base + 0xbf#64) (rightPC : t.rip = base + 0xbf#64)
    (leftIndex : s.regs.get .rcx = 0#64) (rightIndex : t.regs.get .rcx = 0#64)
    (leftLive : s.ms = none) (rightLive : t.ms = none) (target : canonical (base + 0xbf#64) = true)
    (leftApart : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (s.regs.get .rsi) i + BitVec.ofNat 64 k.val - s.regs.get .rsp).toNat)
    (rightApart : ∀ i < 17, ∀ k : Fin 8,
      136 ≤ (wordAddress (t.regs.get .rsi) i + BitVec.ofNat 64 k.val - t.regs.get .rsp).toNat)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (source : s.regs.get .rsi = t.regs.get .rsi)
    (n : Nat) (within : n ≤ 17) :
    observations (absorbPrefix n) s = observations (absorbPrefix n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := runRoundCode (absorbPrefix n) s
    let b := runRoundCode (absorbPrefix n) t
    have before := absorb_prefix base s leftPC leftIndex leftLive target leftApart n (by omega)
    have before' := absorb_prefix base t rightPC rightIndex rightLive target rightApart n (by omega)
    have after := absorb_prefix base s leftPC leftIndex leftLive target leftApart (n + 1) within
    have after' := absorb_prefix base t rightPC rightIndex rightLive target rightApart (n + 1) within
    have aLive : (runRoundCode absorbCycle a).ms = none := by simpa only [absorbPrefix, run_append] using after.live
    have bLive : (runRoundCode absorbCycle b).ms = none := by simpa only [absorbPrefix, run_append] using after'.live
    have data : dataTrace absorbCycle a = dataTrace absorbCycle b := by
      rw [absorb_cycle_data _ n before.live before.index, absorb_cycle_data _ n before'.live before'.index,
        before.stack, before'.stack, before.source, before'.source, stack, source]
    have cycle := linear_observations absorbCycle a b (by decide +kernel) (before.pc.trans before'.pc.symm)
      aLive bLive data
    rw [absorbPrefix, observations_append, observations_append, ih (by omega), cycle]

private theorem prepare_data (s : Cpu) (live : s.ms = none) :
    dataTrace preparePermutation s =
      [⟨true, wordAddress (s.regs.get .rsp) 50, 8⟩, ⟨false, wordAddress (s.regs.get .rsp) 51, 8⟩,
       ⟨true, wordAddress (s.regs.get .rsp) 51, 8⟩] := by
  simp (config := { decide := true }) [dataTrace, preparePermutation, localAccesses, dataAccesses,
    operandAccess, add_reg_imm, store_reg, Ea.addr, Ea.offset, Regs.get_set_ne, wordAddress, live]

private theorem last_flag_data (s : Cpu) :
    dataTrace afterBlock s = [⟨false, wordAddress (s.regs.get .rsp) 52, 8⟩] := by
  simp [dataTrace, afterBlock, localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, wordAddress]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem block_public {base : Val} {code : List Instr} (identified : roundCode = some code)
    (s t : Cpu) (m n : Nat → UInt64) (left : BlockEntry base s m) (right : BlockEntry base t n)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (source : s.regs.get .rsi = t.regs.get .rsi) :
    observations (blockCode code) s = observations (blockCode code) t := by
  obtain ⟨outS, _, l⟩ := run_block identified s m left
  obtain ⟨outT, _, r⟩ := run_block identified t n right
  have first := linear_observations [absorbSetup] s t (by decide +kernel) (left.pc.trans right.pc.symm)
    l.absorbLive r.absorbLive rfl
  have apartS : ∀ i < 17, ∀ k : Fin 8, 136 ≤
      (wordAddress ((absorbStart s).regs.get .rsi) i + BitVec.ofNat 64 k.val - (absorbStart s).regs.get .rsp).toNat := by
    rw [l.absorbStack, l.absorbSource]
    exact left.separated
  have apartT : ∀ i < 17, ∀ k : Fin 8, 136 ≤
      (wordAddress ((absorbStart t).regs.get .rsi) i + BitVec.ofNat 64 k.val - (absorbStart t).regs.get .rsp).toNat := by
    rw [r.absorbStack, r.absorbSource]
    exact right.separated
  have mixed := absorbed_public base (absorbStart s) (absorbStart t) l.absorbPC r.absorbPC l.absorbCount
    r.absorbCount l.absorbLive r.absorbLive left.absorbTarget apartS apartT
    (l.absorbStack.trans (stack.trans r.absorbStack.symm))
    (l.absorbSource.trans (source.trans r.absorbSource.symm)) 17 (by decide)
  have sMix := absorb_prefix base (absorbStart s) l.absorbPC l.absorbCount l.absorbLive
    left.absorbTarget apartS 17 (by decide)
  have tMix := absorb_prefix base (absorbStart t) r.absorbPC r.absorbCount r.absorbLive
    right.absorbTarget apartT 17 (by decide)
  have sReady : (permutationStart s).ms = none := by simpa [Cpu.stopped] using l.ready.running
  have tReady : (permutationStart t).ms = none := by simpa [Cpu.stopped] using r.ready.running
  have mixLiveS : (afterAbsorb s).ms = none := sMix.live
  have mixLiveT : (afterAbsorb t).ms = none := tMix.live
  have prepared := linear_observations preparePermutation (afterAbsorb s) (afterAbsorb t) (by decide +kernel)
    (sMix.pc.trans tMix.pc.symm) sReady tReady (by
      rw [prepare_data _ mixLiveS, prepare_data _ mixLiveT, l.absorbedStack, r.absorbedStack, stack])
  have rightReady : PermutationEntry base (s.regs.get .rsp) (base + 0x700#64) (permutationStart t) 0 24 :=
    stack.symm ▸ r.ready
  have perm := permutation_public identified left.roundTarget 24 0 (permutationStart s) (permutationStart t)
    (by decide) l.ready rightReady
  let a := runRoundCode (permutationCode code 24) (permutationStart s)
  let b := runRoundCode (permutationCode code 24) (permutationStart t)
  obtain ⟨_, sEnd, _, _, _⟩ := run_permutation identified left.roundTarget 24 0 (permutationStart s) (by decide) l.ready
  obtain ⟨_, tEnd, _, _, _⟩ := run_permutation identified right.roundTarget 24 0 (permutationStart t) (by decide) r.ready
  have one (cpu : Cpu) : runRoundCode [absorbSetup] cpu = absorbStart cpu := rfl
  have aLive : (runRoundCode afterBlock a).ms = none := by
    simpa only [blockCode, run_append, one] using outS.live
  have bLive : (runRoundCode afterBlock b).ms = none := by
    simpa only [blockCode, run_append, one] using outT.live
  have branch := linear_observations afterBlock a b (by decide +kernel)
    (sEnd.pc.trans tEnd.pc.symm) aLive bLive (by rw [last_flag_data, last_flag_data, sEnd.stack, tEnd.stack, stack])
  have mix (cpu : Cpu) : runRoundCode (absorbPrefix 17) (absorbStart cpu) = afterAbsorb cpu := rfl
  have prepare (cpu : Cpu) : runRoundCode preparePermutation (afterAbsorb cpu) = permutationStart cpu := rfl
  dsimp only [a, b] at branch
  simp only [blockCode, observations_append, run_append, one, mix, prepare, first, mixed, prepared, perm, branch]

end Crypto.Keccak256.X86_64
