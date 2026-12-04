import Proofs.BlsFp6Sub.RISCVEntry
import Proofs.BlsFp6Sub.RISCVCoefficient

namespace Crypto.BlsFp6Sub.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

local notation "F2" => Crypto.BlsFp2Sub.RISCV64.execute

def firstReady (s : CPU) : CPU := runDecoded enter s
def firstEntry (s : CPU) : CPU := dispatch 0 (firstReady s)
def firstReturned (s : CPU) : CPU := F2 (firstEntry s)
def secondReady (s : CPU) : CPU := prepare 1 (firstReturned s)
def secondEntry (s : CPU) : CPU := dispatch 1 (secondReady s)
def secondReturned (s : CPU) : CPU := F2 (secondEntry s)
def thirdReady (s : CPU) : CPU := prepare 2 (secondReturned s)
def thirdEntry (s : CPU) : CPU := dispatch 2 (thirdReady s)
def thirdReturned (s : CPU) : CPU := F2 (thirdEntry s)
def fullRun (s : CPU) : CPU := runDecoded ((callerLeave 0).map .core) (thirdReturned s)

structure Ready (start curr : CPU) (lane : Fin 3) : Prop where
  pc : curr.pc = start.pc + BitVec.ofNat 64 (callOffset lane)
  stack : curr.reg 2#5 = start.reg 2#5 - 112#64
  output : curr.reg 10#5 = start.reg 10#5 + coefficientOffset lane
  left : curr.reg 11#5 = start.reg 11#5 + coefficientOffset lane
  right : curr.reg 12#5 = start.reg 12#5 + coefficientOffset lane
  savedDst : curr.reg 9#5 = start.reg 10#5
  savedLeft : curr.reg 18#5 = start.reg 11#5
  savedRight : curr.reg 19#5 = start.reg 12#5

theorem first_ready (s : CPU) : Ready s (firstReady s) 0 := by
  have shape := Crypto.BlsFp2Add.RISCV64.lower_setup s
  refine ⟨shape.pc, shape.sp, ?_, ?_, ?_, shape.dstSaved, shape.leftSaved, shape.rightSaved⟩
  · simpa only [show coefficientOffset 0 = 0#64 from rfl, BitVec.add_zero] using shape.dst
  · simpa only [show coefficientOffset 0 = 0#64 from rfl, BitVec.add_zero] using shape.left
  · simpa only [show coefficientOffset 0 = 0#64 from rfl, BitVec.add_zero] using shape.right

structure Returned (start out : CPU) (lane : Fin 3) : Prop where
  pc : out.pc = start.pc + BitVec.ofNat 64 (callOffset lane + 4)
  stack : out.reg 2#5 = start.reg 2#5 - 112#64
  savedDst : out.reg 9#5 = start.reg 10#5
  savedLeft : out.reg 18#5 = start.reg 11#5
  savedRight : out.reg 19#5 = start.reg 12#5

theorem call_result (start curr : CPU) (lane : Fin 3) (ready : Ready start curr lane)
    (boundary : Crypto.BlsFp2Sub.RISCV64.Boundary (dispatch lane curr)) :
    Returned start (F2 (dispatch lane curr)) lane := by
  let entry := dispatch lane curr
  have outcome := coefficient_effect entry boundary
  refine ⟨?_, outcome.stack.trans ((dispatch_reg lane curr _ (by decide)).trans ready.stack), ?_, ?_, ?_⟩
  · rw [outcome.pc, dispatch_link, ready.pc, BitVec.ofNat_add, BitVec.add_assoc]
  · exact (outcome.saved 2).trans ((dispatch_reg lane curr _ (by decide)).trans ready.savedDst)
  · exact (outcome.saved 3).trans ((dispatch_reg lane curr _ (by decide)).trans ready.savedLeft)
  · exact (outcome.saved 4).trans ((dispatch_reg lane curr _ (by decide)).trans ready.savedRight)

theorem next_ready (start curr : CPU) (previous next : Fin 3)
    (prior : Returned start curr previous) (nonzero : next.val ≠ 0)
    (site : callOffset previous + 4 + 12 = callOffset next) :
    Ready start (prepare next curr) next := by
  obtain ⟨_, pc, stack, dst, left, right⟩ := prepare_nonzero next nonzero curr
  refine ⟨?_, stack.trans prior.stack, dst.trans ?_, left.trans ?_, right.trans ?_, ?_, ?_, ?_⟩
  · rw [pc, prior.pc, BitVec.add_assoc, ← show BitVec.ofNat 64 12 = 12#64 from rfl,
      ← BitVec.ofNat_add, site]
  · rw [prior.savedDst]
    rfl
  · rw [prior.savedLeft]
    rfl
  · rw [prior.savedRight]
    rfl
  all_goals
    have unchanged (r : Crypto.RISCV64.Reg) (kept : ([9#5,18#5,19#5] : List _).contains r = true) :
        (prepare next curr).reg r = curr.reg r := by
      apply Crypto.AES128CTR.RISCV64.run_keeps_register
      intro op member hit
      have eligible : ((args next).map Crypto.AES128CTR.RISCV64.Op.core).all
          (fun i => i.registerTarget.all (fun q => !([9#5,18#5,19#5].contains q))) = true := by
        fin_cases next <;> decide +kernel
      have valid := List.all_eq_true.mp eligible op member
      rw [hit] at valid
      change (![9#5,18#5,19#5].contains r) = true at valid
      rw [kept] at valid
      contradiction
    first
    | exact (unchanged 9 (by decide)).trans prior.savedDst
    | exact (unchanged 18 (by decide)).trans prior.savedLeft
    | exact (unchanged 19 (by decide)).trans prior.savedRight

end Crypto.BlsFp6Sub.RISCV64
