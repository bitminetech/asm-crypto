import Proofs.P256PointLoad.X86Compare
import Proofs.P256PointLoad.OtherCallLayout

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 11000
set_option maxHeartbeats 5000000

def errorStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 5), 5⟩
def reject (displacement : Val) : Instr := ⟨.jcc .ae displacement, 6⟩

theorem checks_bound : atOffset 0x64 = some errorStatus ∧ atOffset 0x69 = some (reject 0x17f) ∧
    atOffset 0xb9 = some errorStatus ∧ atOffset 0xbe = some (reject 0x12a) := by decide +kernel

private def disposition (s : Cpu) : Cpu := { s with regs := s.regs.set .rax 5#64, rip := s.rip + 5#64 }

private theorem set_error (s : Cpu) (live : s.ms = none) : step errorStatus s = disposition s := by
  simp [errorStatus, disposition, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc,
    show Size.d.mask = 0xffffffff#64 from rfl]

structure BranchResult (target : Val) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 11#64 + (if s.flags.cf then 0#64 else target)
  memory : t.mem = s.mem
  status : t.regs.get .rax = 5#64
  live : t.ms = none
  other : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

private theorem branch_after_cmp (s : Cpu) (target : Val) (live : s.ms = none)
    (address : canonical (s.rip + 11#64 + target) = true) :
    BranchResult target s (execute [errorStatus, reject target] s) := by
  have ok : canonical ((disposition s).rip + 6#64 + target) = true := by
    change canonical (s.rip + 5#64 + 6#64 + target) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using address
  change BranchResult target s (step (reject target) (step errorStatus s))
  rw [set_error _ live, reject, step_jcc _ _ (show (disposition s).ms = none from live) (fun _ => ok)]
  by_cases taken : s.flags.cf = true <;>
    constructor <;> simp [disposition, Cc.eval, taken, Cpu.setRip, live, BitVec.add_assoc, BitVec.reduceAdd]
  all_goals
    intro r distinct
    exact Regs.get_set_ne _ _ _ _ (fun eq => distinct eq.symm)

structure CheckResult (target : Val) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 38#64 + (if (limbs s).value < (modulusWordsAt s).value then 0#64 else target)
  memory : t.mem = s.mem
  status : t.regs.get .rax = 5#64
  live : t.ms = none
  other : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

theorem comparison_path (s : Cpu) (target : Val) (live : s.ms = none)
    (address : canonical (s.rip + 38#64 + target) = true) :
    CheckResult target s (execute (compareModulus ++ [errorStatus, reject target]) s) := by
  let compared := execute compareModulus s
  have test := compare_effect s live
  have atBranch : canonical (compared.rip + 11#64 + target) = true := by
    rw [show compared.rip = s.rip + 27#64 from test.pc]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using address
  have path := branch_after_cmp compared target test.live atBranch
  have accepts : compared.flags.cf = decide ((limbs s).value < (modulusWordsAt s).value) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using compare_accept s live)
  rw [execute_append]
  refine ⟨?_, path.memory.trans test.memory, path.status, path.live, fun r h => (path.other r h).trans (test.saved r h)⟩
  rw [path.pc, show compared.rip = s.rip + 27#64 from test.pc, accepts]
  simp [BitVec.add_assoc, BitVec.reduceAdd]

structure CheckedCoordinate (off : Nat) (displacement : Val) (s t : Cpu) : Prop where
  next : t.rip = s.rip + 66#64 +
    (if (digestWords (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 off)).value < (modulusWordsAt s).value then 0#64 else displacement)
  words : limbs t = digestWords (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 off)
  memory : t.mem = s.mem
  status : t.regs.get .rax = 5#64
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  pool : t.regs.get .r15 = s.regs.get .r15
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none

def rangeCheck (off : Nat) (displacement : Val) : List Instr :=
  loadCoordinate off ++ (compareModulus ++ [errorStatus, reject displacement])

theorem read_and_check (s : Cpu) (off : Nat) (displacement : Val) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 66#64 + displacement) = true) :
    CheckedCoordinate off displacement s (execute (rangeCheck off displacement) s) := by
  let loaded := execute (loadCoordinate off) s
  let out := execute (compareModulus ++ [errorStatus, reject displacement]) loaded
  have coordinate := coordinate_effect s off live
  have target : canonical (loaded.rip + 38#64 + displacement) = true := by
    rw [show loaded.rip = s.rip + 28#64 from coordinate.pc]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using canonicalTarget
  have checked := comparison_path loaded displacement (coordinate.live.trans live) target
  rw [rangeCheck, execute_append]
  change CheckedCoordinate off displacement s out
  have table : modulusWordsAt loaded = modulusWordsAt s := by
    rw [modulusWordsAt, modulusWordsAt, coordinate.memory,
      coordinate.saved .r15 (by decide) (by decide) (by decide) (by decide)]
  have keep (reg : GPR) (a : reg ≠ .rax) (b : reg ≠ .r8) (c : reg ≠ .r9) (d : reg ≠ .r10) (e : reg ≠ .r11) :
      out.regs.get reg = s.regs.get reg := (checked.other reg a).trans (coordinate.saved reg b c d e)
  refine ⟨?_, ?_, checked.memory.trans coordinate.memory, checked.status,
    keep .rbp (by decide) (by decide) (by decide) (by decide) (by decide),
    keep .rbx (by decide) (by decide) (by decide) (by decide) (by decide),
    keep .r15 (by decide) (by decide) (by decide) (by decide) (by decide),
    keep .rsp (by decide) (by decide) (by decide) (by decide) (by decide), checked.live⟩
  · rw [show out.rip = _ from checked.pc, coordinate.words, table, show loaded.rip = s.rip + 28#64 from coordinate.pc]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · have same (reg : GPR) (distinct : reg ≠ .rax) : out.regs.get reg = loaded.regs.get reg := checked.other reg distinct
    have outputWords : limbs out = limbs loaded := by
      simp only [limbs, same .r8 (by decide), same .r9 (by decide), same .r10 (by decide), same .r11 (by decide)]
    exact outputWords.trans coordinate.words

end Crypto.P256.PointLoad.X86_64
