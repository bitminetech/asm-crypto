import Proofs.BlsSimpleSwu.ARMFirstCopy

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsSwuG.ARM64 (inputArea outputArea)
open Crypto.BlsSwuG.ARM64 renaming layout → curveLayout, frame → curveFrame

def curveSite (second : Bool) : CallSite := if second then .curveTwo else .curveOne

structure CurveReady (base : Address) (origin current : State) (second : Bool) : Prop extends
    LocalState base origin current (curveSite second).start where
  canonical : reduced (read (layout base origin) current.mem (.work 5))

def curveTable (base : Address) := regionSlice (literalArea base .table) 0 192

theorem curve_table_base (base : Address) : (curveTable base).base = (literalArea base .table).base := by
  simp [curveTable,regionSlice]

structure CurveGeometry (base : Address) (origin e : State) : Prop where
  pc : e.pc = curveAt base
  src : inputArea e false = (Operand.work 5).region (layout base origin)
  constants : inputArea e true = curveTable base
  dst : outputArea e = (Operand.work 4).region (layout base origin)
  scratch : curveFrame e = (layout base origin).child

variable {base : Address} {origin s : State} {second : Bool}

theorem curve_geometry (p : CurveReady base origin s second) :
    CurveGeometry base origin (entered (curveSite second) s) := by
  let e := entered (curveSite second) s
  have call := entered_effect (curveSite second) base s p.cursor.pc
  have here : e.pc = curveAt base := by rw [call.pc]; cases second <;> rfl
  refine ⟨here,?_,?_,?_,?_⟩
  · change Region.mk (e.readReg64 .x0) 96 = _
    rw [call.first]
    cases second <;> simp [curveSite, CallSite.first,p.cursor.stack, Operand.region,layout,Layout.workArea,regionSlice]
  · change Region.mk (e.pc + BitVec.ofInt 64 BlsSwuG.arm64CurveDelta) 192 = _
    rw [here,table_base,← curve_table_base]
    rfl
  · change Region.mk (e.readReg64 .x1) 96 = _
    rw [call.second]
    cases second <;> simp [curveSite, CallSite.second,p.cursor.stack,Operand.region,layout,Layout.workArea,regionSlice]
  · change Region.mk (e.sp - 1456#64) 1456 = _
    rw [call.stack,p.cursor.stack,← child_base origin _ (by decide : 1456 ≤ 1456)]
    rfl

theorem curve_table_inside (c : Invocation base) {a : Address} (m : (curveTable base).Contains a) :
    (literalArea base .table).Contains a :=
  regionSlice_inside _ 0 192 (c.validLiteral .table) (by change 192 ≤ 288; decide) a m

theorem curve_parameters (c : Invocation base) (p : CurveReady base c.cpu s second) :
    let e := entered (curveSite second) s
    BlsSwuG.canonicalInputs (fun i => BlsSwuG.read (curveLayout e) e.mem (.input i)) := by
  intro e
  have call := entered_effect (curveSite second) base s p.cursor.pc
  have geo := curve_geometry p
  have table : (curveLayout e).inputBase true = (literalArea base .table).base :=
    (congrArg Region.base geo.constants).trans (curve_table_base base)
  have x : (curveLayout e).inputBase false = (Operand.work 5).addr (layout base c.cpu) :=
    congrArg Region.base geo.src
  have valueX : BlsSwuG.read (curveLayout e) e.mem (.input .x) =
      read (layout base c.cpu) s.mem (.work 5) := by
    change (BlsFp6Neg.readFp2 e.mem ((curveLayout e).inputBase false + 0#64)).values = _
    rw [x,BitVec.add_zero,call.memory]; rfl
  have coeffA : BlsSwuG.read (curveLayout e) e.mem (.input .a) = coefficient 0 := by
    change (BlsFp6Neg.readFp2 e.mem ((curveLayout e).inputBase true + 0#64)).values = _
    rw [table,call.memory]; exact coefficient_read c p.context 0
  have coeffB : BlsSwuG.read (curveLayout e) e.mem (.input .b) = coefficient 1 := by
    change (BlsFp6Neg.readFp2 e.mem ((curveLayout e).inputBase true + 96#64)).values = _
    rw [table,call.memory]; exact coefficient_read c p.context 1
  refine ⟨?_,coeffA,coeffB⟩
  intro i
  change reduced (BlsSwuG.read (curveLayout e) e.mem (.input i))
  cases i with
  | x => rw [valueX]; exact p.canonical
  | a => rw [coeffA]; exact encoded_reduced EthLib.Cryptography.Bls.HashToCurve.Aprime
  | b => rw [coeffB]; exact encoded_reduced EthLib.Cryptography.Bls.HashToCurve.Bprime

#print axioms curve_table_base
#print axioms curve_geometry
#print axioms curve_table_inside
#print axioms curve_parameters

end Crypto.BlsSimpleSwu.ARM64
