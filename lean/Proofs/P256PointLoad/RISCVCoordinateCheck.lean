import Proofs.P256PointLoad.RISCVCoordinates
import Proofs.P256PointLoad.RISCVRange

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.Kzg.FrFromDigest (digestWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def checkedCoordinate (off : Nat) (target : Addr) (s : CPU) : CPU :=
  execute (compareModulus ++ [errorStatus, reject target]) (runDecoded (loadCoordinate off) s)

structure CheckedCoordinate (off : Nat) (target : Addr) (s t : CPU) : Prop where
  pc : t.pc = s.pc + 366#64 +
    (if (digestWords s.mem (s.reg 18 + BitVec.ofNat 64 off)).value < (modulusWordsAt s).value then 4#64 else target)
  words : comparisonWords t = digestWords s.mem (s.reg 18 + BitVec.ofNat 64 off)
  memory : t.mem = s.mem
  status : t.reg 10 = 5#64
  stack : t.reg 2 = s.reg 2
  pool : t.reg 27 = s.reg 27
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9

theorem check_coordinate_effect (off : Nat) (target : Addr) (s : CPU) :
    CheckedCoordinate off target s (checkedCoordinate off target s) := by
  let decoded := runDecoded (loadCoordinate off) s
  have decodedView := coordinate_effect off s
  have outcome := comparison_path decoded target
  have pool : decoded.reg 27 = s.reg 27 :=
    coordinate_keeps off s 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  have stack : decoded.reg 2 = s.reg 2 :=
    coordinate_keeps off s 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have output : decoded.reg 9 = s.reg 9 :=
    coordinate_keeps off s 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have constants : modulusWordsAt decoded = modulusWordsAt s := by
    unfold modulusWordsAt
    rw [pool, decodedView.memory]
  have words : comparisonWords decoded = digestWords s.mem (s.reg 18 + BitVec.ofNat 64 off) := decodedView.limbs
  refine ⟨?_, outcome.words.trans words, outcome.memory.trans decodedView.memory, outcome.status,
    outcome.stack.trans stack, outcome.pool.trans pool, outcome.input.trans decodedView.pointer, outcome.output.trans output⟩
  change (execute (compareModulus ++ [errorStatus, reject target]) decoded).pc = _
  have position : decoded.pc = s.pc + 296#64 := decodedView.pc
  rw [outcome.pc, position, words, constants, BitVec.add_assoc s.pc 296#64 70#64]
  rfl

end Crypto.P256.PointLoad.RISCV64
