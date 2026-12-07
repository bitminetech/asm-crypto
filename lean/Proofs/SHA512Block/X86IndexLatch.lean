import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86InputWord
import Proofs.SHA512Block.X86ScheduleWord

namespace Crypto.SHA512Block.X86_64

open X86

def indexLatch (limit : BitVec 64) (delta : BitVec 64) : List Instr :=
  [⟨.un .inc .q (.reg .rbp), 3⟩,
    ⟨.bin .cmp .q (.reg .rbp) (.imm limit), 4⟩,
    ⟨.jcc .b delta, 2⟩]

def scheduleLatch := indexLatch 80#64 (-83#64)

theorem scheduleLatch_decodes :
    ((Crypto.SHA512Blocks.Image.X86_64.drop 38).take 3).mapM
      decodeChunk = some scheduleLatch := by decide +kernel

theorem unpackLatch_same : unpackWordLatch = indexLatch 16#64 (-20#64) := rfl

theorem indexLatch_effect (s : Cpu) (live : s.ms = none) (limit delta : BitVec 64)
    (back : canonical (s.rip + 9#64 + delta) = true) :
    let next := s.regs.get .rbp + 1#64
    let out := run (indexLatch limit delta) s
    out.regs = s.regs.set .rbp next ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + 9#64 + (if next < limit then delta else 0#64) := by
  let next := s.regs.get .rbp + 1#64
  let tested : Cpu := {s with
    regs := s.regs.set .rbp next
    rip := s.rip + 7#64
    flags := Flags.sub .q next limit (step ⟨.un .inc .q (.reg .rbp), 3⟩ s).flags}
  have setup : run ((indexLatch limit delta).take 2) s = tested := by
    change step ⟨.bin .cmp .q (.reg .rbp) (.imm limit), 4⟩
      (step ⟨.un .inc .q (.reg .rbp), 3⟩ s) = tested
    simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand, Value.writeView_q, Value.trunc_q,
      Regs.get_set_same, Flags.addResult, tested, next, BitVec.add_assoc]
  have branch : run (indexLatch limit delta) s =
      step ⟨.jcc .b delta, 2⟩ (run ((indexLatch limit delta).take 2) s) := rfl
  dsimp only
  rw [branch, setup]
  have awake : tested.ms = none := live
  have condition : Cc.b.eval tested.flags = decide (next < limit) := by
    simp [tested, Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult,
      Value.trunc_q, Value.uval, BitVec.lt_def]
  have target : tested.rip + BitVec.ofNat 64 2 + delta = s.rip + 9#64 + delta := by
    change s.rip + 7#64 + 2#64 + delta = _
    rw [BitVec.add_assoc s.rip]
    rfl
  have good : canonical (tested.rip + BitVec.ofNat 64 2 + delta) = true := by rw [target]; exact back
  simp only [X86.step, Cpu.stopped, awake, Option.isSome, Bool.false_eq_true, if_false,
    show (Op.jcc .b delta).lockIllegal = false from rfl, condition, Cpu.setRipChecked,
    Cpu.setRip, good, if_true]
  by_cases take : next < limit
  · simp [next] at take
    simpa [take, tested, next] using target
  · change ¬ s.regs.get .rbp + 1#64 < limit at take
    have stopped : decide (next < limit) = false := decide_eq_false take
    simp only [stopped, Bool.false_eq_true, if_false, if_neg take]
    simp [tested, next, BitVec.add_assoc]

end Crypto.SHA512Block.X86_64
