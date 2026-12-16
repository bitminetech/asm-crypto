import Proofs.KzgFft.RISCVRuntime
set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)

structure AtField (c : Context) (s : CPU) (i : Coords) (op : Field) : Prop where
  ready : Ready c s
  index : op.Legal i c.req.n
  pc : s.pc = receiver c.base op
  stack : s.reg 2#5 = c.frame.low
  ret : s.reg 1#5 = link c.base op
  left : s.reg 10#5 = (op.left c.req c.frame i).base
  right : s.reg 11#5 = (op.right c.req c.frame i).base
  dest : s.reg 12#5 = (op.dest c.req c.frame i).base

variable {c : Context} {s : CPU} {i : Coords} {op : Field}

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
  have eq : FrMul.RISCV64.constantRegion s = pool c := by
    unfold FrMul.RISCV64.constantRegion FrMul.RISCV64.poolAddress
    rw [target]
    rfl
  refine ⟨ready.layout,target,h.stack,by change 80 ≤ 80;decide,
    by change (s.reg 1#5).toNat % 2 = 0;rw [h.ret];exact ready.link_aligned _,
    ready.code.bytes .mul,ready.product.valid,ready.mulAlign,ready.mulExec,ready.suffix,ready.product.away,
    ?_,?_,?_,?_,?_,?_,ready.read,ready.product.frozen,?_,ready.write⟩
  · rw [eq];exact ready.constants.away
  · rw [eq];exact ready.constants.valid
  · rw [eq];exact ready.poolAligned
  · rw [eq];exact ready.poolRead
  · unfold FrMul.RISCV64.poolAddress;rw [target];exact ready.modulusMatches
  · unfold FrMul.RISCV64.poolAddress;rw [target];exact ready.inverseMatches
  · rw [eq];exact ready.constants.frozen

end Crypto.Kzg.Fft.RISCV64
