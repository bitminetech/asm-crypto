import Proofs.KzgFrPow.X86ProductPath
import Proofs.KzgFrMul.X86Call

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (NativeResult stackRegion resultRegion Inputs native_result accumWords reducedState)

def ProductSite.return (site : ProductSite) (base : Val) : Val :=
  base + BitVec.ofNat 64 (site.callOffset + 5)

def ProductSite.answer (site : ProductSite) (s : Cpu) :=
  accumWords (reducedState (site.callee s))

structure ProductEntry (site : ProductSite) (base : Val) (s : Cpu) : Prop where
  pc : (site.callee s).rip = productBase base
  live : (site.callee s).ms = none
  stack : (site.callee s).regs.get .rsp = s.regs.get .rsp - 8#64
  left : (site.callee s).regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 site.left
  right : (site.callee s).regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 site.right
  destination : (site.callee s).regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 site.output
  link : (site.callee s).mem.readSize .q ((site.callee s).regs.get .rsp) = site.return base

theorem ProductSite.enter (site : ProductSite) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset)
    (live : s.ms = none) (target : canonical (productBase base) = true) : ProductEntry site base s := by
  obtain ⟨left, right, destination, stack, _, active, _⟩ := site.preparation_effect s live
  have entered := site.callee_effect s pc live target
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [entered]
  · rw [entered]
    exact active
  · rw [entered, Regs.get_set_same]
  · rw [entered, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]
    exact left
  · rw [entered, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
    exact right
  · rw [entered, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)]
    exact destination
  · rw [entered, Regs.get_set_same]
    exact readSize_writeSize_q _ _ _

theorem ProductSite.run (site : ProductSite) {base : Val} {s : Cpu}
    (entered : ProductEntry site base s)
    (inputs : Inputs (site.callee s) (productBase base))
    (stack : (stackRegion (site.callee s)).Valid)
    (output : (resultRegion (site.callee s)).Valid)
    (apart : (stackRegion (site.callee s)).Disjoint (resultRegion (site.callee s)))
    (canonicalLink : canonical (site.return base) = true) :
    NativeResult (site.callee s) (site.result s) (site.answer s) ∧
      (site.result s).rip = site.return base ∧ (site.result s).regs.get .rsp = s.regs.get .rsp := by
  have can : canonical ((site.callee s).mem.readSize .q ((site.callee s).regs.get .rsp)) = true :=
    entered.link.symm ▸ canonicalLink
  have ran := native_result _ _ inputs stack output apart can
  refine ⟨ran, ran.returns.trans entered.link, ?_⟩
  change (execute Crypto.Kzg.FrMul.X86_64.program (site.callee s)).regs.get .rsp = _
  rw [ran.stack, entered.stack, BitVec.sub_add_cancel]

end Crypto.Kzg.FrPow.X86_64
