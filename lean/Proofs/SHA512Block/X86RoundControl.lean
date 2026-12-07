import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86EightRounds
import Proofs.Poly1305.X86Code

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.Poly1305.X86_64 (decodeChunk)

theorem round_step_pc (op : RoundOp) (width : Nat) (s : Cpu)
    (live : s.ms = none) (valid : op.supported = true) :
    (step ⟨op.instr, width⟩ s).rip = s.rip + BitVec.ofNat 64 width := by
  cases op with
  | binary kind dst src =>
    cases kind <;> simp_all [RoundOp.supported, RoundOp.instr, X86.step, Cpu.stopped,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip,
      Cpu.setReg, Cpu.setFlags, Cpu.undefBit]
  | move dst src | addIndexed dst src disp =>
    simp [RoundOp.instr, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags]
  | rotate dst count =>
    simp [RoundOp.instr, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit]
    split <;> rfl

private theorem round_block_pc (ops : List (RoundOp × Nat)) (s : Cpu)
    (live : s.ms = none) (valid : ops.all (fun p => p.1.supported) = true) :
    (run (instructions ops) s).rip = s.rip + BitVec.ofNat 64 (ops.map Prod.snd).sum := by
  induction ops generalizing s with
  | nil => simp [instructions, run]
  | cons head tail ih =>
    obtain ⟨op, width⟩ := head
    simp only [List.all_cons, Bool.and_eq_true] at valid
    have effect := round_step op s width live valid.1
    change (run (instructions tail) (step ⟨op.instr, width⟩ s)).rip =
      s.rip + BitVec.ofNat 64 (width + (tail.map Prod.snd).sum)
    rw [ih _ effect.2 valid.2, round_step_pc _ _ _ live valid.1, BitVec.add_assoc, BitVec.ofNat_add]

theorem eightRoundRun_pc (s : Cpu) (n : Nat) (live : s.ms = none) (bound : n ≤ 8) :
    (eightRoundRun s n).rip = s.rip + BitVec.ofNat 64
      (((List.range n).map fun i => ((groupRound i).map Prod.snd).sum).sum) := by
  induction n with
  | zero => simp [eightRoundRun]
  | succ n ih =>
    have forms : ∀ i : Fin 8, (groupRound i.val).all (fun p => p.1.supported) = true := by decide +kernel
    have prev := (eightRoundRun_effect s live n (by omega)).2.1
    change (run (instructions (groupRound n)) (eightRoundRun s n)).rip = _
    rw [round_block_pc _ _ prev (forms ⟨n, by omega⟩), ih (by omega),
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      BitVec.add_assoc, BitVec.ofNat_add]

theorem eightRoundRun_latch (s : Cpu) (live : s.ms = none) :
    (eightRoundRun s 8).rip = s.rip + 870#64 := by
  rw [eightRoundRun_pc _ _ live (by decide)]
  rfl

def groupLatch : List Instr := [
  ⟨.bin .add .q (.reg .rbp) (.imm 8#64), 4⟩,
  ⟨.bin .cmp .q (.reg .rbp) (.imm 80#64), 4⟩,
  ⟨.jcc .b (-884#64), 6⟩]

theorem groupLatch_decodes :
    ((Crypto.SHA512Blocks.Image.X86_64.drop 315).take 3).mapM
      decodeChunk = some groupLatch := by decide +kernel

private theorem increment_round (i : Fin 10) :
    Flags.addResult .q (BitVec.ofNat 64 (8 * i.val)) 8#64 = BitVec.ofNat 64 (8 * (i.val + 1)) := by
  fin_cases i <;> decide +kernel

private theorem next_group (i : Fin 10) (flags : Flags) :
    Cc.b.eval (Flags.sub .q (BitVec.ofNat 64 (8 * (i.val + 1))) 80#64 flags) =
      decide (i.val + 1 < 10) := by
  fin_cases i <;> simp [Cc.eval, Flags.sub, Flags.subResult, Flags.subCF, Flags.fromResult, Value.trunc_q, Value.uval]

theorem groupLatch_effect (i : Fin 10) (s : Cpu) (live : s.ms = none)
    (index : s.regs.get .rbp = BitVec.ofNat 64 (8 * i.val))
    (back : canonical (s.rip - 870#64) = true) :
    let out := run groupLatch s
    out.rip = s.rip + (if i.val + 1 < 10 then -870#64 else 14#64) ∧
      out.regs = s.regs.set .rbp (BitVec.ofNat 64 (8 * (i.val + 1))) ∧
      out.mem = s.mem ∧ out.ms = none := by
  let next := BitVec.ofNat 64 (8 * (i.val + 1))
  let tested : Cpu := {s with
    regs := s.regs.set .rbp next
    rip := s.rip + 8#64
    flags := Flags.sub .q next 80#64 (Flags.add .q (BitVec.ofNat 64 (8 * i.val)) 8#64 s.flags)}
  have setup : run (groupLatch.take 2) s = tested := by
    change step ⟨.bin .cmp .q (.reg .rbp) (.imm 80#64), 4⟩
      (step ⟨.bin .add .q (.reg .rbp) (.imm 8#64), 4⟩ s) = _
    simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand, Value.writeView_q, Value.trunc_q,
      Regs.get_set_same, index, increment_round, tested, next, BitVec.add_assoc]
  have jump : tested.rip + 6#64 + (-884#64) = s.rip - 870#64 := by
    change s.rip + 8#64 + 6#64 + (-884#64) = _
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  dsimp only
  have shape : run groupLatch s = step ⟨.jcc .b (-884#64), 6⟩ (run (groupLatch.take 2) s) := rfl
  rw [shape, setup]
  have awake : tested.ms = none := live
  have condition : Cc.b.eval tested.flags = decide (i.val + 1 < 10) := next_group i _
  have jumpCanonical : canonical (tested.rip + BitVec.ofNat 64 6 + (-884#64)) = true := by
    rw [show BitVec.ofNat 64 6 = 6#64 from rfl, jump]
    exact back
  simp only [X86.step, Cpu.stopped, awake, Option.isSome, Bool.false_eq_true, if_false,
    show (Op.jcc .b (-884#64)).lockIllegal = false from rfl,
    condition, Cpu.setRipChecked, Cpu.setRip, jumpCanonical, if_true]
  by_cases more : i.val + 1 < 10
  · simp only [more, decide_true, if_true]
    exact ⟨jump.trans (BitVec.sub_eq_add_neg _ _), rfl, rfl, trivial⟩
  · simp [more, tested, next, BitVec.add_assoc]

end Crypto.SHA512Block.X86_64
