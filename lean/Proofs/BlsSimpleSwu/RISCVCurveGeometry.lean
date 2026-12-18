import Proofs.BlsSimpleSwu.RISCVFirstCopy
import Proofs.BlsSwuG.RISCVPaired

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsSwuG.RISCV64 (inputArea outputArea)
open Crypto.BlsSwuG.RISCV64 renaming layout → curveLayout, frame → curveFrame

def curveSite (second : Bool) : CallSite := if second then .curveTwo else .curveOne

structure CurveReady (base : Addr) (origin current : CPU) (second : Bool) : Prop extends
    LocalState base origin current (curveSite second).start where
  canonical : reduced (read (layout origin) current.mem (.work 5))

def curveTable (s : CPU) := regionSlice (literalArea s .table) 0 192

theorem curve_table_base (s : CPU) : (curveTable s).base = (literalArea s .table).base := by
  simp [curveTable,regionSlice]

structure CurveGeometry (origin e : CPU) : Prop where
  pc : e.pc = curveAt origin.pc
  src : inputArea e false = (Operand.work 5).region (layout origin)
  constants : inputArea e true = curveTable origin
  dst : outputArea e = (Operand.work 4).region (layout origin)
  scratch : curveFrame e = (layout origin).child

variable {base : Addr} {origin s : CPU} {second : Bool}

theorem curve_geometry (c : Invocation base) (p : CurveReady base c.cpu s second) :
    CurveGeometry c.cpu (entered (curveSite second) base s) := by
  let e := entered (curveSite second) base s
  have call := entered_effect (curveSite second) base s
  have pc : e.pc = curveAt c.cpu.pc := by
    rw [c.pc,show e.pc = _ from call.pc]; cases second <;> rfl
  refine ⟨pc,?_,?_,?_,?_⟩
  · change Region.mk (e.reg 10#5) 96 = _
    rw [show e.reg 10#5 = _ from call.first]
    cases second <;> exact congrArg (fun p => Region.mk (p + 480#64) 96) p.cursor.stack
  · change Region.mk (e.pc + BitVec.ofInt 64 BlsSwuG.riscvCurveDelta) 192 = _
    rw [pc,curveAt,BitVec.add_assoc]
    change Region.mk (literalArea c.cpu .table).base 192 = _
    simp [curveTable,regionSlice]
  · change Region.mk (e.reg 11#5) 96 = _
    rw [show e.reg 11#5 = _ from call.second]
    cases second <;> exact congrArg (fun p => Region.mk (p + 384#64) 96) p.cursor.stack
  · change Region.mk (e.reg 2#5 - 1552#64) 1552 = _
    rw [show e.reg 2#5 = _ from call.stack,p.cursor.stack,← child_base c.cpu 1552 (by decide)]
    rfl

theorem curve_table_inside (c : Invocation base) {a : Addr} (m : (curveTable c.cpu).Contains a) :
    (literalArea c.cpu .table).Contains a :=
  regionSlice_inside _ 0 192 (c.literals .table).extent (by change 192 ≤ 288; decide) a m

theorem curve_parameters (c : Invocation base) (p : CurveReady base c.cpu s second) :
    let e := entered (curveSite second) base s
    BlsSwuG.canonicalInputs (fun i => BlsSwuG.RISCV64.read (curveLayout e) e.mem (.input i)) := by
  intro e
  have call := entered_effect (curveSite second) base s
  have geo := curve_geometry c p
  have table : (curveLayout e).inputBase true = (literalArea c.cpu .table).base :=
    (congrArg Region.base geo.constants).trans (curve_table_base c.cpu)
  have x : (curveLayout e).inputBase false = (Operand.work 5).addr (layout c.cpu) :=
    congrArg Region.base geo.src
  have valueX : BlsSwuG.RISCV64.read (curveLayout e) e.mem (.input .x) =
      read (layout c.cpu) s.mem (.work 5) := by
    change (BlsFp6Neg.readFp2 e.mem ((curveLayout e).inputBase false + 0#64)).values = _
    rw [x,BitVec.add_zero,show e.mem = s.mem from call.memory]; rfl
  have coeffA : BlsSwuG.RISCV64.read (curveLayout e) e.mem (.input .a) = coefficient 0 := by
    change (BlsFp6Neg.readFp2 e.mem ((curveLayout e).inputBase true + 0#64)).values = _
    rw [table,show e.mem = s.mem from call.memory]; exact coefficient_read c p.context 0
  have coeffB : BlsSwuG.RISCV64.read (curveLayout e) e.mem (.input .b) = coefficient 1 := by
    change (BlsFp6Neg.readFp2 e.mem ((curveLayout e).inputBase true + 96#64)).values = _
    rw [table,show e.mem = s.mem from call.memory]; exact coefficient_read c p.context 1
  refine ⟨?_,coeffA,coeffB⟩
  intro i
  change reduced (BlsSwuG.RISCV64.read (curveLayout e) e.mem (.input i))
  cases i with
  | x => rw [valueX]; exact p.canonical
  | a => rw [coeffA]; exact encoded_reduced EthLib.Cryptography.Bls.HashToCurve.Aprime
  | b => rw [coeffB]; exact encoded_reduced EthLib.Cryptography.Bls.HashToCurve.Bprime

#print axioms curve_table_base
#print axioms curve_geometry
#print axioms curve_table_inside
#print axioms curve_parameters

end Crypto.BlsSimpleSwu.RISCV64
