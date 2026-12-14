import Proofs.Secp256k1ModPow.X86Copies
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.X86_64 (read64_write64)

structure ChildEntry (site : ProductSite) (base : Val) (s t : Cpu) : Prop where
  bodyPC : t.rip = base + BitVec.ofNat 64 multiplierOffset
  returnPC : t.mem.readSize .q (t.regs.get .rsp) = s.rip + BitVec.ofNat 64 (site.prepSize + 5)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  result : t.regs.get .rcx = s.regs.get .rsp + site.dstOffset
  left : t.regs.get .rdi = s.regs.get .rsp + site.leftOffset
  right : t.regs.get .rsi = s.regs.get .rsp + site.rightOffset
  table : t.regs.get .rdx = s.regs.get .r12
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 (site.prepSize + 5))
  live : t.ms = none
  callerSaved : ∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → t.regs.get r = s.regs.get r

set_option maxRecDepth 8500 in
set_option maxHeartbeats 3600000 in
theorem ProductSite.child_entry (site : ProductSite) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 multiplierOffset) = true) :
    ChildEntry site base s (site.callee s) := by
  have form := site.call_effect s base live pc canonicalTarget
  have e := site.prepare_effect s live
  rw [form]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, e.live, ?_⟩
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 (site.prepSize + 5))).readSize .q
      (((site.ready s).regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp) = _
    rw [Regs.get_set_same]
    exact read64_write64 _ _ _
  · change (((site.ready s).regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp) = _
    exact Regs.get_set_same _ _ _
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rcx)).trans e.result
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans e.left
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans e.right
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans e.table
  · intro r sp dst lhs rhs tbl
    exact (Regs.get_set_ne _ _ _ _ sp.symm).trans (e.saved r dst lhs rhs tbl)

end Crypto.Secp256k1.ModPow.X86_64
