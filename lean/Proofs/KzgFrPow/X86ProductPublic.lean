import Proofs.KzgFrPow.X86ControlPublic
import Proofs.KzgFrPow.X86RoundResources

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (lea_stack)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.Kzg.FrMul.X86_64 (public_trace PublicPointers)

theorem RoundProductReady.public {site : ProductSite} {base : Val} {a b : Authority}
    {s t : Cpu} (left : RoundProductReady site base a s) (right : RoundProductReady site base b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : site.events s = site.events t := by
  have pc := left.pc.trans right.pc.symm
  have sPrepared := site.preparation_effect s left.alive
  have tPrepared := site.preparation_effect t right.alive
  have sCall := site.enter left.pc left.alive left.target
  have tCall := site.enter right.pc right.alive right.target
  have pointers : PublicPointers (site.callee s) (site.callee t) := ⟨
    sCall.stack.trans ((congrArg (· - 8#64) stack).trans tCall.stack.symm),
    sCall.destination.trans ((congrArg (· + BitVec.ofNat 64 site.output) stack).trans tCall.destination.symm),
    sCall.left.trans ((congrArg (· + BitVec.ofNat 64 site.left) stack).trans tCall.left.symm),
    sCall.right.trans ((congrArg (· + BitVec.ofNat 64 site.right) stack).trans tCall.right.symm)⟩
  have prep : publicEvents site.preparation s = publicEvents site.preparation t := by
    apply pure_observe (pc := pc) (liveS := sPrepared.2.2.2.2.2.1) (liveT := tPrepared.2.2.2.2.2.1)
    · intro i hit u
      cases site <;> simp only [ProductSite.preparation, List.mem_cons, List.not_mem_nil, or_false] at hit <;>
        rcases hit with rfl | rfl | rfl <;> rfl
    · cases site <;> decide +kernel
  have cPC : (site.prepare s).rip = (site.prepare t).rip :=
    sPrepared.2.2.2.2.2.2.trans
      ((congrArg (· + BitVec.ofNat 64 (site.callOffset - site.offset)) pc).trans tPrepared.2.2.2.2.2.2.symm)
  have cSP : (site.prepare s).regs.get .rsp = (site.prepare t).regs.get .rsp :=
    sPrepared.2.2.2.1.trans (stack.trans tPrepared.2.2.2.1.symm)
  rw [ProductSite.events, ProductSite.events, public_trace left.inputs right.inputs pointers]
  congr 1
  rw [ProductSite.callCode, powEvents_append, powEvents_append]
  have plain : site.preparation.all (fun i => !checkedSIMD i) = true := by cases site <;> decide +kernel
  rw [scalar_events plain, scalar_events plain, prep]
  congr 1
  change [((site.prepare s).rip, site.instruction, [(⟨true, (site.prepare s).regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)])] =
    [((site.prepare t).rip, site.instruction, [(⟨true, (site.prepare t).regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)])]
  rw [cPC, cSP]

end Crypto.Kzg.FrPow.X86_64
