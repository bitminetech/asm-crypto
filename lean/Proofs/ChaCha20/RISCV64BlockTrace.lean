import Proofs.ChaCha20.RISCV64BlockReplay

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access Instruction)

private def observedRegisters (op : Op) : List Reg :=
  match op with
  | .core (.scalar ⟨.load _ _ base _, _⟩) | .core (.scalar ⟨.store _ _ base _, _⟩) => [base]
  | .core (.scalar ⟨.branch _ lhs rhs _, _⟩) => [lhs, rhs]
  | .core (.scalar ⟨.ret, _⟩) => [1#5]
  | _ => []

private def writeSources (op : Op) : Option (List Reg) :=
  match op with
  | .core (.scalar ⟨.addi _ src _, _⟩) => some [src]
  | _ => none

private def visibleRegs (timer : Bool) : List Reg :=
  [0#5, 1#5, 2#5, keyReg, counterReg, nonceReg, outputReg] ++ if timer then [6#5] else []

private def publicInstruction (timer : Bool) (op : Op) : Bool :=
  (observedRegisters op).all (fun r => decide (r ∈ visibleRegs timer)) &&
    (match op.destination with
    | none => true
    | some dst => decide (dst ∉ visibleRegs timer) ||
      ((writeSources op).map (fun regs => regs.all fun r => decide (r ∈ visibleRegs timer))).getD false)

structure SameBlockAddresses (s t : CPU) : Prop where
  pc : s.pc = t.pc
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5
  key : key s = key t
  counter : s.reg counterReg = t.reg counterReg
  nonce : nonce s = nonce t
  output : destination s = destination t

private structure Addresses (timer : Bool) (s t : CPU) : Prop where
  pc : s.pc = t.pc
  equal : ∀ r ∈ visibleRegs timer, s.reg r = t.reg r

private theorem SameBlockAddresses.addresses {s t : CPU} (same : SameBlockAddresses s t) :
    Addresses false s t := by
  refine ⟨same.pc, ?_⟩
  intro r hr
  simp only [visibleRegs, Bool.false_eq_true, if_false, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact same.link
  · exact same.stack
  · exact same.key
  · exact same.counter
  · exact same.nonce
  · exact same.output

private theorem observations_next {s t : CPU} {op : Op} (pc : s.pc = t.pc)
    (reads : ∀ r ∈ observedRegisters op, s.reg r = t.reg r) :
    op.accesses s = op.accesses t ∧ (op.step s).pc = (op.step t).pc := by
  cases op with
  | addImmediateWord =>
    simp [Op.step, Op.accesses, pc, Crypto.RISCV64.CPU.put]
  | core i =>
    cases i with
    | sub | lui | jal =>
      simp [Op.step, Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
        Crypto.RISCV64.CPU.put, pc]
    | scalar i =>
      rcases i with ⟨i, width⟩
      cases i <;>
        simp [Op.step, Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put,
          Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.advance, pc, observedRegisters] at reads ⊢
      all_goals simp [reads]
      all_goals split <;> simp_all

private theorem update_visible {s t : CPU} {op : Op} {r : Reg}
    (dest : op.destination = some r)
    (hasSources : (writeSources op).isSome = true)
    (reads : ∀ src ∈ (writeSources op).getD [], s.reg src = t.reg src) :
    (op.step s).reg r = (op.step t).reg r := by
  cases op with
  | addImmediateWord => contradiction
  | core op =>
    cases op with
    | sub | lui | jal => contradiction
    | scalar i =>
      rcases i with ⟨i, width⟩
      cases i <;> try contradiction
      case addi dst src imm =>
        have : dst = r := Option.some.inj dest
        subst dst
        have agree := reads src (by simp [writeSources])
        simp [Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, agree]

private theorem public_step {s t : CPU} {op : Op} {timer : Bool}
    (policy : publicInstruction timer op = true) (same : Addresses timer s t) :
    op.accesses s = op.accesses t ∧ Addresses timer (op.step s) (op.step t) := by
  unfold publicInstruction at policy
  obtain ⟨observe, writes⟩ := Bool.and_eq_true_iff.mp policy
  have ⟨events, next⟩ := observations_next same.pc (fun r h =>
    same.equal r (of_decide_eq_true (List.all_eq_true.mp observe r h)))
  refine ⟨events, next, ?_⟩
  intro r hr
  by_cases changes : op.destination = some r
  · rw [changes] at writes
    simp only [hr, not_true_eq_false, decide_false, Bool.false_or] at writes
    cases sources : writeSources op with
    | none => simp [sources] at writes
    | some seen =>
      apply update_visible changes (by simp [sources])
      intro src hs
      have known : seen.all (fun r => decide (r ∈ visibleRegs timer)) = true := by simpa [sources] using writes
      exact same.equal src (of_decide_eq_true (List.all_eq_true.mp known src (by simpa [sources] using hs)))
  · rw [op.keeps_register s r changes, op.keeps_register t r changes]
    exact same.equal r hr

def observations : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: tail, s => op.accesses s :: observations tail (op.step s)

theorem BlockReplay.observed {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (path : BlockReplay base s code events t) : observations code s = events := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact congrArg (List.cons _) ih

theorem observations_append (first last : List Op) (cpu : CPU) :
    observations (first ++ last) cpu = observations first cpu ++ observations last (execute first cpu) := by
  induction first generalizing cpu with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons _) (ih (i.step cpu))

private theorem public_trace {timer : Bool} (ops : List Op) (s t : CPU)
    (known : ops.all (publicInstruction timer) = true) (same : Addresses timer s t) :
    observations ops s = observations ops t ∧ Addresses timer (execute ops s) (execute ops t) := by
  induction ops generalizing s t with
  | nil => exact ⟨rfl, same⟩
  | cons i tail ih =>
    have checks := Bool.and_eq_true_iff.mp known
    have ⟨one, next⟩ := public_step checks.1 same
    have ⟨rest, final⟩ := ih (i.step s) (i.step t) checks.2 next
    exact ⟨congrArg₂ List.cons one rest, final⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
private theorem policies :
    (saveCode ++ loadCode).all (publicInstruction false) = true ∧
    scalarRound.all (publicInstruction true) = true ∧
    (feedCode ++ restoreCode).all (publicInstruction true) = true := by decide +kernel

private theorem suffix_policy (n : Nat) :
    (loopPath n ++ (feedCode ++ restoreCode)).all (publicInstruction true) = true := by
  induction n with
  | zero => exact policies.2.2
  | succ n ih =>
    simpa only [loopPath, List.replicate_succ, List.flatten_cons, List.append_assoc, List.all_append,
      policies.2.1, Bool.true_and] using ih

set_option maxHeartbeats 2800000 in
private theorem counter_initialized (s : CPU) : (execute (saveCode ++ loadCode) s).reg 6#5 = 10#64 := by
  simpa only [execute, List.foldl_append] using (load_effect (execute saveCode s)).2.2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5100000 in
theorem block_public_trace {s t : CPU} (same : SameBlockAddresses s t) :
    observations blockPath s = observations blockPath t := by
  let before := saveCode ++ loadCode
  let a := execute before s
  let b := execute before t
  have ⟨head, publicAfter⟩ := public_trace before s t policies.1 same.addresses
  have ready : Addresses true a b := by
    refine ⟨publicAfter.pc, ?_⟩
    intro r seen
    change r ∈ ([0#5, 1#5, 2#5, keyReg, counterReg, nonceReg, outputReg] : List Reg) ++ [6#5] at seen
    rcases List.mem_append.mp seen with regular | timer
    · exact publicAfter.equal r (by simpa only [visibleRegs, Bool.false_eq_true, if_false, List.append_nil])
    · obtain rfl := List.mem_singleton.mp timer
      exact (counter_initialized _).trans (counter_initialized _).symm
  have ⟨tail, _⟩ := public_trace (loopPath 10 ++ (feedCode ++ restoreCode)) a b (suffix_policy 10) ready
  have form : blockPath = before ++ (loopPath 10 ++ (feedCode ++ restoreCode)) := by
    simp only [before, blockPath, List.append_assoc]
  rw [form, observations_append before _ s, observations_append before _ t]
  exact congrArg₂ List.append head tail

end Crypto.ChaCha20.RISCV64
