import Proofs.KzgQuotientInDomain.RISCVBatchCall
import Proofs.KzgQuotientInDomain.RISCVMulCall

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)

structure AtField (c : Context) (s : CPU) (i : Nat) (op : Field) : Prop where
  ready : Ready c s
  index : i < 4096
  pc : s.pc = receiver c.base op.site
  stack : s.reg 2#5 = c.frame.low
  ret : s.reg 1#5 = link c.base op.site
  left : s.reg 10#5 = (op.left c.req c.frame i).base
  right : s.reg 11#5 = (op.right c.req c.frame i).base
  dest : s.reg 12#5 = (op.dest c.req c.frame i).base

variable {c : Context} {s : CPU} {i : Nat} {op : Field}

theorem AtField.blocks (h : AtField c s i op) :
    Triple c.req c.frame ⟨s.reg 10#5,32⟩ ⟨s.reg 11#5,32⟩ ⟨s.reg 12#5,32⟩ := by
  rw [h.left,h.right,h.dest]
  apply triple (op := op) h.ready.layout h.index <;> cases op <;> rfl

theorem AtField.inputs (h : AtField c s i op) {x y : Fr}
    (a : Inputs c.req c.frame i op (view s) x y) :
    residue (view s) (s.reg 10#5) = FrInverse.encodeValue x ∧
    residue (view s) (s.reg 11#5) = FrInverse.encodeValue y := by
  rw [h.left,h.right]
  exact ⟨a.left,a.right⟩

theorem AtField.multiply (h : AtField c s i op) (target : s.pc = c.mul) :
    Multiply.Support c.req c.frame c.mul s := by
  have ready := h.ready
  have table := ready.tables
  rw [← c.target] at target ⊢
  have eq : FrMul.RISCV64.constantRegion s =
      Crypto.Kzg.FrPow.RISCV64.modulusArea (BatchInverse.RISCV64.Inversion.powerAt c.inv) := by
    unfold FrMul.RISCV64.constantRegion FrMul.RISCV64.poolAddress
    rw [target]
    rfl
  refine ⟨ready.layout,target,h.stack,by change 80 ≤ 592;decide,
    by change (s.reg 1#5).toNat % 2 = 0;rw [h.ret];exact ready.link_aligned _,
    table.code.bytes .multiply,table.codeValid .multiply,table.codeAlignment .multiply,
    table.exec .multiply,ready.suffix,table.codeAway .multiply,?_,?_,?_,?_,?_,?_,
    ready.read,ready.apart.mul,?_,ready.write⟩
  · rw [eq];exact table.poolAway
  · rw [eq];exact table.poolExtent
  · rw [eq];exact table.poolAligned
  · rw [eq];exact table.poolRead
  · unfold FrMul.RISCV64.poolAddress;rw [target];exact table.modulusMatch
  · unfold FrMul.RISCV64.poolAddress;rw [target];exact table.inverseMatch
  · rw [eq];exact ready.apart.pool

end Crypto.Kzg.QuotientInDomain.RISCV64
