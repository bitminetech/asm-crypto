import Proofs.BlsFp12Frobenius.RISCVPrepareLane
import Proofs.BlsFp12Frobenius.RISCVMulStage
import Proofs.BlsFp12Frobenius.ARMConjugateStage

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFp6Mul (product)
open Crypto.BlsFpNeg (negateWords)

structure CompletedLane (base : Addr) (initial before current : CPU) (i : Fin 6) : Prop where
  pc : current.pc = base + 122#64
  pointers : Pointers base initial current i.val
  status : current.reg 10#5 = 0#64
  result : LaneFlow (input initial) (output initial) (stack initial) i before.mem current.mem
  spill : ∀ p, (RISCV64.spill initial).Contains p → current.mem.cells p = before.mem.cells p
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → current.reg r = before.reg r

def multiplyArgs (s : CPU) := run readyMultiply s
def multiplyCall (s : CPU) := run [callMultiply] (multiplyArgs s)

def ProductTrace {base : Addr} (c : Invocation base) (s : CPU) (i : Fin 6) (events : List (List Observation)) : Prop :=
  ∃ (ready : MultiplyReady base c.cpu (multiplyCall s) i) (inner : BlsFp2MulStandard.RISCV64.Invocation (multiplySite base)),
    inner.cpu.regs = (multiplyCall s).regs ∧ inner.cpu.pc = (multiplyCall s).pc ∧
    events = (observations readyMultiply s ++ observations [callMultiply] (multiplyArgs s)) ++
      nativeEvents (BlsFp2MulStandard.RISCV64.trace inner.cpu)

set_option maxRecDepth 19000 in
set_option maxHeartbeats 7200000 in
theorem run_lane {base : Addr} (c : Invocation base) {before s : CPU} {past} (prior : Path base c.cpu past s)
    (i : Fin 6) (ready : ScratchLane base c.cpu before s i) :
    ∃ out events, Path base s events out ∧ CompletedLane base c.cpu before out i ∧ ProductTrace c s i events := by
  let args := multiplyArgs s
  let called := multiplyCall s
  have info := multiply_arguments i ready.pointers ready.pc ready.offset ready.degree
  rw [run_append] at info
  have callMem : called.mem = s.mem := info.2.1
  have argPC : args.pc = base + 118#64 := by
    change (run readyMultiply s).pc = _
    have shape : (readyMultiply.map Op.width).sum = 16 := rfl
    rw [linear_run _ _ (by decide +kernel), shape, ready.pc, BitVec.add_assoc]
    rfl
  have prepared := local_fragment c prior fragments_checked.2.2.2.2.2.2.1 ready.pc (pure_grants s).2.2.2.1
  have call := local_fragment c (prior.append prepared) fragments_checked.2.2.2.2.2.2.2.1 argPC
    (pure_grants args).2.2.2.2.1
  have beforeChild := (prior.append prepared).append call
  have chosen : MultiplyReady base c.cpu called i := by
    refine ⟨info.1, info.2.2.2.1, info.2.2.2.2.1, info.2.2.2.2.2.1, info.2.2.2.2.2.2.work, info.2.2.1, ?_⟩
    rw [callMem, ready.value]
    exact ARM64.conjugate_canonical _ ready.original
  obtain ⟨out, path, result⟩ := multiply_stage c beforeChild i chosen info.2.2.2.2.2.2
  have laneValue : (readFp2 out.mem (laneAddr (output c.cpu) i)).values =
      product (conjugatePair (readFp2 before.mem (laneAddr (input c.cpu) i)).values) (table (degree i)).values := by
    have val : (readFp2 out.mem (laneAddr (output c.cpu) i)).values =
        product (readFp2 called.mem (scratch c.cpu)).values (table (degree i)).values := result.value
    rw [val, callMem, ready.value]
    exact congrArg (fun pair => product pair (table (degree i)).values) (conjugate_words _ ready.original)
  have frame (p : Addr) (childAway : ¬ (child c.cpu).Contains p) (tempAway : ¬ (temporary c.cpu).Contains p)
      (resultAway : ¬ (fp2Region (laneAddr (output c.cpu) i)).Contains p) : out.mem.cells p = before.mem.cells p := by
    have unchanged : out.mem.cells p = called.mem.cells p := result.frame p childAway resultAway
    rw [callMem] at unchanged
    exact unchanged.trans (ready.frame p tempAway)
  have laneFrame (p : Addr) (stackAway : ¬ (stack c.cpu).Contains p)
      (resultAway : ¬ (fp2Region (laneAddr (output c.cpu) i)).Contains p) : out.mem.cells p = before.mem.cells p :=
    frame p (fun h => stackAway (child_inside c p h)) (fun h => stackAway (temporary_inside c p h)) resultAway
  have spillFrame (p : Addr) (held : (spill c.cpu).Contains p) : out.mem.cells p = before.mem.cells p :=
    frame p (fun h => child_spill c p ⟨h, held⟩) (fun h => temporary_spill c p ⟨h, held⟩)
      (fun h => c.stackOutput p ⟨spill_inside c p held, lane_inside c.outputValid i p h⟩)
  have registers (r : Reg) (h : r = 3#5 ∨ r = 4#5) : out.reg r = before.reg r := by
    exact (result.registers r h).trans (((fragments_keep args r h).2.2.2.2.2.2.1).trans
      (((fragments_keep s r h).2.2.2.2.2.1).trans (ready.platform r h)))
  refine ⟨out, _, (prepared.append call).append path,
    ⟨result.pc, result.pointers, result.status, ⟨laneValue, laneFrame⟩, spillFrame, registers⟩, ?_⟩
  exact ⟨chosen, multiply_inputs c beforeChild i chosen, rfl, rfl, rfl⟩

end Crypto.BlsFp12Frobenius.RISCV64
