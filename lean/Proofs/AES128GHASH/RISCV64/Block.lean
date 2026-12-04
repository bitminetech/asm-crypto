import Proofs.AES128GHASH.RISCV64.Control
import Proofs.AES128GHASH.RISCV64.Prepare
import Proofs.AES128GHASH.RISCV64.Multiply

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)
open EthLib.Base.ByteOrder (ofBE)

def runBlock (s : CPU) : CPU :=
  runDecoded saveProduct (runMultiply (runDecoded prepareBlock s) 128)

attribute [local irreducible] runMultiply runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem run_block_effect (s : CPU) (constant : hasReduction s) :
    let out := runBlock s
    (limbsState out).input.pack =
      mul ((limbsState s).input.pack ^^^ (packedInput s).pack)
        ((Limbs.mk (s.reg 16#5) (s.reg 17#5)).pack) ∧
    out.mem = s.mem ∧ out.pc = s.pc - 42#64 := by
  let prepared := runDecoded prepareBlock s
  let processed := runMultiply prepared 128
  have setup := prepare_block_effect s
  obtain ⟨limbs, counter, prepPC, prepMemory, prepConstant⟩ := setup
  have ready : hasReduction prepared := prepConstant.trans constant
  have blank : (limbsState prepared).sum = ⟨0, 0⟩ := congrArg LimbsState.sum limbs
  have product := multiply_product prepared ready counter blank
  have path := multiply_effect prepared ready 128 128 (by decide) (by decide) counter
  have endPC : processed.pc = prepared.pc + 68#64 := by simpa using path.2.2.2.2
  have beginPC : prepared.pc = s.pc + 172#64 := prepPC
  have saved := save_effect processed
  have outWord : (limbsState (runBlock s)).input = (limbsState processed).sum := by
    change (limbsState (runDecoded saveProduct processed)).input = _
    rw [saved]
    unfold limbsState Crypto.RISCV64.CPU.reg Crypto.RISCV64.CPU.put
    simp
  have saveMem : (runDecoded saveProduct processed).mem = processed.mem :=
    (congrArg CPU.mem saved).trans rfl
  have outMem : (runBlock s).mem = s.mem := saveMem.trans (path.2.2.1.trans prepMemory)
  refine ⟨?_, outMem, ?_⟩
  · rw [outWord, product, limbs]
    have xors (a b : Limbs) :
        (Limbs.mk (a.high ^^^ b.high) (a.low ^^^ b.low)).pack = a.pack ^^^ b.pack :=
      BitVec.xor_append.symm
    rw [xors]
  · change (runDecoded saveProduct processed).pc = _
    have savePC : (runDecoded saveProduct processed).pc = processed.pc - 282#64 :=
      (congrArg CPU.pc saved).trans rfl
    rw [savePC, endPC, beginPC]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

#print axioms run_block_effect
end AES128GHASH.RV64
