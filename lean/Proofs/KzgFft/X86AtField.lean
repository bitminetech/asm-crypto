import Proofs.KzgFft.X86Runtime
set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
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

structure AtField (c : Context) (s : Cpu) (i : Coords) (op : Field) : Prop where
  ready : Ready c s
  index : op.Legal i c.req.n
  pc : s.rip = receiver c.adx c.base op
  stack : s.regs.get .rsp = c.frame.low - 8#64
  ret : s.mem.readSize .q (s.regs.get .rsp) = link c.base op
  live : s.ms = none
  canonicalPC : canonical (link c.base op) = true
  left : s.regs.get .rdi = (op.left c.req c.frame i).base
  right : s.regs.get .rsi = (op.right c.req c.frame i).base
  dest : s.regs.get .rdx = (op.dest c.req c.frame i).base

variable {c : Context} {s : Cpu} {i : Coords} {op : Field}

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
  exact ⟨ready.layout,target,h.stack,by change 48 ≤ 72;decide,h.live,
    by rw [h.ret];exact h.canonicalPC,ready.mulCode,ready.product.valid,ready.mulExec,ready.rights.separate,
    ready.product.away,ready.constants.away,⟨ready.constants.valid,ready.poolRead⟩,ready.poolAligned,
    ready.modulusMatches,ready.inverseMatches,ready.read,ready.product.frozen,ready.constants.frozen,ready.write⟩

end Crypto.Kzg.Fft.X86_64
