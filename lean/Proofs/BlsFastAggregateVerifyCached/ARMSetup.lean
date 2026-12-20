import Proofs.BlsFastAggregateVerifyCached.ARMCode
import Proofs.BlsG1Mul.ARMInitTrace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Arm64
open Crypto.BlsG1Mul.ARM64 (oneCode zeroCode pool destination one_frame zero_output
  one_native_saved zero_saved one_public zero_public)

open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append checkStraightLine)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

def initX (s : State) := runDecoded (oneCode 18584#64 0) s
def initY (s : State) := runDecoded (oneCode 18548#64 48) (initX s)
def initZ (s : State) := runDecoded (zeroCode 96) (initY s)
def initCode : List Instr := oneCode 18584#64 0 ++ oneCode 18548#64 48 ++ zeroCode 96

structure InitGrants (s : State) : Prop where
  first : WordGrants s.mem (pool s 18584#64) (destination s 0) 6
  second : WordGrants (initX s).mem (pool (initX s) 18548#64) (destination (initX s) 48) 6
  zeros : ∀ i : Fin 6, (initY s).mem.canWrite ((initY s).sp + (96#12).zeroExtend 64 +
    BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true


open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.Poly1305.ARM64 (routineImage)

def firstKey : Instr := .addSubShift .W64 .ADD .x20 .x1 .x9 .LSL 0
def setup := firstKey :: initCode

theorem setup_checked : checkStraightLine (routineImage arm64Instructions) 92 setup = true := by
  decide +kernel

theorem first_effect (s : State) :
    let t := runDecoded [firstKey] s
    t.readReg64 .x20 = s.readReg64 .x1 + s.readReg64 .x9 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 4#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [firstKey,runDecoded,execInstWithSvc,execAddSubShift,evalAddSub,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,shiftVal,shift64,Crypto.ARM64.Imported.addWithCarry64_add]

theorem init_frame (s : State) (grants : InitGrants s) :
    (initZ s).sp = s.sp ∧ (initZ s).status = s.status ∧ (initZ s).pc = s.pc+88#64 ∧
    RegisterFrame nativeSaved s (initZ s) := by
  have x := one_frame s 18584#64 0 grants.first
  have y := one_frame (initX s) 18548#64 48 grants.second
  have z := zero_output (initY s) 96 grants.zeros
  have regX := one_native_saved s 18584#64 0
  have regY := one_native_saved (initX s) 18548#64 48
  have regZ := zero_saved (initY s) 96
  refine ⟨z.stack.trans (y.1.trans x.1), z.live.trans (y.2.1.trans x.2.1), ?_, (regX.trans regY).trans regZ⟩
  change (runDecoded (zeroCode 96) (initY s)).pc = _
  rw [z.pc]
  change (runDecoded (oneCode 18548#64 48) (initX s)).pc + 16#64 = _
  rw [y.2.2]
  change (runDecoded (oneCode 18584#64 0) s).pc + 36#64 + 16#64 = _
  rw [x.2.2, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem init_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : InitGrants s) (gt : InitGrants t) :
    decodedEvents initCode s = decodedEvents initCode t := by
  have xS := one_frame s 18584#64 0 gs.first
  have xT := one_frame t 18584#64 0 gt.first
  have xPC : (initX s).pc = (initX t).pc := xS.2.2.trans ((congrArg (·+36#64) pc).trans xT.2.2.symm)
  have xSP : (initX s).sp = (initX t).sp := xS.1.trans (stack.trans xT.1.symm)
  have yS := one_frame (initX s) 18548#64 48 gs.second
  have yT := one_frame (initX t) 18548#64 48 gt.second
  have yPC : (initY s).pc = (initY t).pc := yS.2.2.trans ((congrArg (·+36#64) xPC).trans yT.2.2.symm)
  have ySP : (initY s).sp = (initY t).sp := yS.1.trans (xSP.trans yT.1.symm)
  have first := one_public 18584#64 0 pc stack gs.first gt.first
  have second := one_public 18548#64 48 xPC xSP gs.second gt.second
  have third := zero_public 96 yPC ySP gs.zeros gt.zeros
  unfold initCode
  repeat rw [Crypto.HMACSHA256.ARM64.decodedEvents_append]
  change (decodedEvents (oneCode 18584#64 0) s ++ decodedEvents (oneCode 18548#64 48) (initX s)) ++
      decodedEvents (zeroCode 96) (initY s) =
    (decodedEvents (oneCode 18584#64 0) t ++ decodedEvents (oneCode 18548#64 48) (initX t)) ++
      decodedEvents (zeroCode 96) (initY t)
  rw [first,second,third]

#print axioms setup_checked
#print axioms first_effect
#print axioms init_frame
#print axioms init_public

end Crypto.BlsFastAggregateVerifyCached.ARM64
