import Proofs.BlsSimpleSwu.ARMWrite
import Proofs.BlsFp2Mul.ScalarMemory
import Proofs.BlsFpAdd.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsFpNeg (modulus Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpAdd.ARM64 (Operands constantAddr)
open Crypto.BlsFp6Mul (fromFp reduced)
open EthLib.Cryptography.Bls (Fp)

variable {base : Address} {origin s : State}

structure ScalarReady (base : Address) (origin current : State) : Prop extends
    LocalState base origin current 288 where
  canonical : reduced (read (layout base origin) current.mem (.work 7))

structure ScalarArgs (base : Address) (origin e : State) : Prop where
  dst : e.readReg64 .x0 = (Operand.work 7).addr (layout base origin)
  src : e.readReg64 .x1 = (Operand.work 7).addr (layout base origin)
  one : e.readReg64 .x2 = (literalArea base .one).base
  pool : constantAddr e = (literalArea base .scalarModulus).base

theorem scalar_args (p : ScalarReady base origin s) : ScalarArgs base origin (entered .plusOne s) := by
  have e := entered_effect .plusOne base s p.cursor.pc
  constructor
  · simp only [e.first, CallSite.first, p.cursor.stack]; rfl
  · simp only [e.second, CallSite.second, p.cursor.stack]; rfl
  · simp only [e.third, CallSite.third, p.cursor.pc, BitVec.add_assoc]; rfl
  · rw [constantAddr,e.pc]; rfl

theorem one_value (c : Invocation base) (ctx : Context base c.cpu s) :
    (readWords s.mem (literalArea base .one).base).value = fromFp Fp.one := by
  rw [ctx.literal_words c .one (Nat.le_refl 48),c.constants.one]
  decide +kernel

private theorem limb (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by omega

theorem scalar_operands (c : Invocation base) (p : ScalarReady base c.cpu s) :
    Operands (entered .plusOne s) := by
  let e := entered .plusOne s
  have a := scalar_args p
  have ctx := (LocalState.call (site := .plusOne) p.toLocalState).2
  have edge := entered_effect .plusOne base s p.cursor.pc
  let w := Operand.work 7
  have low (i : Fin 6) : i.val * 8 + 8 ≤ (w.region (layout base c.cpu)).bytes := by
    change i.val * 8 + 8 ≤ 96
    omega
  constructor
  · rw [a.src]
    exact fun i => caller_region_read _ _ (Operand.valid (layout_valid c) w) (operand_read c ctx w) _ _ (low i)
  · rw [a.one]
    exact fun i => caller_region_read _ _ (c.validLiteral .one)
      (fun q h => ctx.read q (c.readLiteral .one q h)) _ _ (limb i)
  · rw [a.pool]
    exact fun i => caller_region_read _ _ (c.validLiteral .scalarModulus)
      (fun q h => ctx.read q (c.readLiteral .scalarModulus q h)) _ _ (limb i)
  · rw [a.pool, ctx.literal_words c .scalarModulus (Nat.le_refl 48)]
    exact c.constants.directModulus .scalarModulus (by simp)
  · rw [a.dst]
    exact fun i => caller_region_write _ _ (Operand.valid (layout_valid c) w)
      (fun q h => ctx.write q (c.writeFrame q (slot_inside c 7 h))) _ _ (low i)
  · rw [a.src, edge.memory]; exact p.canonical.1
  · rw [a.one, one_value c ctx]; exact Fp.one.lt

#print axioms scalar_args
#print axioms one_value
#print axioms scalar_operands

end Crypto.BlsSimpleSwu.ARM64
