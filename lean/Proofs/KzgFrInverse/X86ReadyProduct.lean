import Proofs.KzgFrInverse.X86ProductInputs

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants loaded localAccesses)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Keccak256 (byteLength)

private theorem callGrants {site : ProductSite} {base : Val} {a : Authority} {s : Cpu}
    (ready : InputsReady site base a s) : DataGrants a site.callCode s := by
  have prepared := site.preparation_effect s ready.live
  have granted := ready.memory.link_grant true
  let u := site.prepare s
  have sp : u.regs.get .rsp = s.regs.get .rsp := prepared.2.2.2.1
  have memory : DataPermitted a ⟨true, u.regs.get .rsp - 8#64, 8⟩ := by
    rw [sp]
    exact granted
  have empty (step : Instr) (state : Cpu) (shape : localAccesses state step = some []) :
      ∃ data, localAccesses state step = some data ∧ ∀ d ∈ data, DataPermitted a d :=
    ⟨[], shape, by simp⟩
  have invoke : DataGrants a [site.instruction] u := by
    refine ⟨⟨[⟨true, u.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, trivial⟩
    intro e seen
    exact List.mem_singleton.mp seen ▸ memory
  cases site <;> exact ⟨empty _ _ rfl, empty _ _ rfl, empty _ _ rfl, invoke⟩

theorem InputsReady.ready {site : ProductSite} {base : Val} {auth : Authority} {s : Cpu}
    (p : InputsReady site base auth s)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (caller : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) auth)
    (productCode : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s)
    (callee : CodeAuthority mulInstructions (multiplyAddress base) auth)
    (link : canonical (site.return base) = true) :
    RoundProductReady site base auth s := by
  have entry := site.enter p.pc p.live p.target
  have regions := site.regions entry
  obtain ⟨footprint, frame, separate⟩ := p.memory.product_areas site regions
  exact ⟨p.pc, p.live, code, caller, productCode, callee, callGrants p, p.target, link,
    p.product_inputs, p.memory.product_grants site entry, footprint, frame, separate⟩

theorem ProductSite.link_canonical (site : ProductSite) {base : Val} {a : Authority}
    (exec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) a) :
    canonical (site.return base) = true := (exec.code (site.callOffset + 5) (by cases site <;> decide +kernel)).1

end Crypto.Kzg.FrInverse.X86_64
