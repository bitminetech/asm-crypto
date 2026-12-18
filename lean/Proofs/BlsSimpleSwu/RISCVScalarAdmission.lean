import Proofs.BlsSimpleSwu.RISCVWrite

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpAdd.RISCV64 (CallGrants constantAddr)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (fromFp reduced)
open EthLib.Cryptography.Bls (Fp)

variable {base : Addr} {s : CPU}

structure ScalarReady (base : Addr) (origin current : CPU) : Prop extends
    LocalState base origin current 204 where
  canonical : reduced (read (layout origin) current.mem (.work 7))

structure ScalarArgs (origin e : CPU) : Prop where
  dst : e.reg 10#5 = (Operand.work 7).addr (layout origin)
  src : e.reg 11#5 = (Operand.work 7).addr (layout origin)
  one : e.reg 12#5 = (literalArea origin .one).base
  pool : constantAddr e.pc = (literalArea origin .scalarModulus).base
  pc : e.pc = scalarAt origin.pc

theorem scalar_args (c : Invocation base) (p : ScalarReady base c.cpu s) :
    ScalarArgs c.cpu (entered .plusOne base s) := by
  have e := entered_effect .plusOne base s
  have pc : (entered .plusOne base s).pc = scalarAt c.cpu.pc := by rw [c.pc]; exact e.pc
  refine ⟨e.first.trans ?_,e.second.trans ?_,e.third.trans ?_,?_,pc⟩
  · exact congrArg (· + 672#64) p.cursor.stack
  · exact congrArg (· + 672#64) p.cursor.stack
  · change s.pc + BitVec.ofNat 64 (riscvOneDelta - 204) = _
    rw [p.cursor.pc,BitVec.add_assoc]
    exact congrArg (· + BitVec.ofNat 64 riscvOneDelta) c.pc.symm
  · rw [pc]; rfl

theorem one_value (c : Invocation base) (ctx : Context c.cpu s) :
    (readLimbs s.mem (literalArea c.cpu .one).base).value = fromFp Fp.one := by
  refine (congrArg BlsFpNeg.Words.value (Context.literal_words c ctx .one (Nat.le_refl 48))).trans (c.constants.one.trans ?_)
  decide +kernel

theorem scalar_operands (c : Invocation base) (p : ScalarReady base c.cpu s) :
    let e := entered .plusOne base s
    CallGrants e ∧ readLimbs e.mem (constantAddr e.pc) = modulusWords ∧
    (readLimbs e.mem (e.reg 11#5)).value < modulus ∧
    (readLimbs e.mem (e.reg 12#5)).value < modulus := by
  have ctx := entered_context (base := base) (c := c) .plusOne p.context
  have a := scalar_args c p
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [a.src]
    intro off al fit
    exact operand_window c ctx (.work 7) off al (by change off+8 ≤ 96; omega)
  · rw [a.one]; exact literal_window c ctx .one
  · rw [a.pool]; exact literal_window c ctx .scalarModulus
  · rw [a.dst]
    intro off al fit
    exact target_window c ctx 7 off al (by change off+8 ≤ 96; omega)
  · rw [a.pool]
    exact (Context.literal_words c ctx .scalarModulus (Nat.le_refl 48)).trans
      (c.constants.directModulus _ (by simp))
  · rw [a.src,(entered_effect .plusOne base s).memory]; exact p.canonical.1
  · rw [a.one,one_value c ctx]; decide +kernel

#print axioms scalar_args
#print axioms one_value
#print axioms scalar_operands

end Crypto.BlsSimpleSwu.RISCV64
