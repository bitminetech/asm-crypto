import Proofs.KzgQuotientInDomain.X86BatchCall
import Proofs.KzgQuotientInDomain.X86MulCall

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)

structure AtField (c : Context) (s : Cpu) (i : Nat) (op : Field) : Prop where
  ready : Ready c s
  index : i < 4096
  pc : s.rip = receiver c.adx c.base op.site
  stack : s.regs.get .rsp = c.frame.low - 8#64
  ret : s.mem.readSize .q (s.regs.get .rsp) = link c.base op.site
  live : s.ms = none
  canonicalPC : canonical (link c.base op.site) = true
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  left : s.regs.get .rdi = (op.left c.req c.frame i).base
  right : s.regs.get .rsi = (op.right c.req c.frame i).base
  dest : s.regs.get .rdx = (op.dest c.req c.frame i).base

variable {c : Context} {s : Cpu} {i : Nat} {op : Field}

theorem AtField.blocks (h : AtField c s i op) :
    Triple c.req c.frame ⟨s.regs.get .rdi,32⟩ ⟨s.regs.get .rsi,32⟩ ⟨s.regs.get .rdx,32⟩ := by
  rw [h.left,h.right,h.dest]
  apply triple (op := op) h.ready.layout h.index <;> cases op <;> rfl

theorem AtField.inputs (h : AtField c s i op) {x y : Fr}
    (a : Inputs c.req c.frame i op (view s) x y) :
    residue (view s) (s.regs.get .rdi) = FrInverse.encodeValue x ∧
    residue (view s) (s.regs.get .rsi) = FrInverse.encodeValue y := by
  rw [h.left,h.right]
  exact ⟨a.left,a.right⟩

theorem AtField.multiply (h : AtField c s i op) (target : s.rip = c.mul) :
    Multiply.Support c.req c.frame c.mul c.auth s := by
  have ready := h.ready
  have table := ready.tables
  have code := h.mulCode
  rw [← c.target] at target code ⊢
  refine ⟨ready.layout,target,h.stack,by change 48 ≤ 400;decide,h.live,
    by rw [h.ret];exact h.canonicalPC,table.product,table.productExtent,?_,ready.rights.separate,
    table.mulAway,table.poolAway,⟨table.poolExtent,table.poolRead⟩,ready.pool,table.modulusMatches,
    table.inverseMatches,ready.read,code,ready.apart.pool,ready.write⟩
  intro p hp
  have hit : (BatchInverse.X86_64.Multiply.address c.inv).toNat ≤ p.toNat ∧
      p.toNat < (BatchInverse.X86_64.Multiply.address c.inv).toNat + Crypto.Keccak256.byteLength Crypto.Kzg.FrMul.x86Instructions := hp
  have bound : (p - BatchInverse.X86_64.Multiply.address c.inv).toNat < Crypto.Keccak256.byteLength Crypto.Kzg.FrMul.x86Instructions := by
    rw [BitVec.toNat_sub]
    have := p.isLt
    omega
  have ok := table.productAccess _ bound
  change canonical (BatchInverse.X86_64.Multiply.address c.inv + BitVec.ofNat 64 (p - BatchInverse.X86_64.Multiply.address c.inv).toNat) = true ∧
    c.auth.executable (BatchInverse.X86_64.Multiply.address c.inv + BitVec.ofNat 64 (p - BatchInverse.X86_64.Multiply.address c.inv).toNat) at ok
  rw [Crypto.ARM64.Imported.address_reconstruct] at ok
  exact ok

end Crypto.Kzg.QuotientInDomain.X86_64
