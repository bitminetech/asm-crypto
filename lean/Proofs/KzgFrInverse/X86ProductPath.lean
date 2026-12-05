import Proofs.KzgFrInverse.X86ProductTrace
import Proofs.KzgFrInverse.X86Fragments

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses loaded execute_append)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrMul.X86_64 (Inputs CallGrants program)

def ProductSite.callCode (site : ProductSite) := site.preparation ++ [site.instruction]

theorem ProductSite.call_checked (site : ProductSite) :
    Wrapper.power.checkFragment site.offset site.callCode = true := by cases site <;> decide +kernel

theorem ProductSite.entry_replay (site : ProductSite) {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = powerBase base + BitVec.ofNat 64 site.offset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (exec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) auth)
    (data : DataGrants auth site.callCode s)
    (alive : (site.callee s).ms = none) :
    LinkedReplay base auth s (publicEvents site.callCode s) (site.callee s) := by
  have enters : execute site.callCode s = site.callee s := by
    rw [ProductSite.callCode, execute_append]
    rfl
  have running : (execute site.callCode s).ms = none := by rw [enters]; exact alive
  have first := fragment_replay site.call_checked pc code exec data running
  rwa [enters] at first

def ProductSite.events (site : ProductSite) (s : Cpu) :=
  publicEvents site.callCode s ++ Crypto.Kzg.FrMul.X86_64.observe program (site.callee s)

theorem ProductSite.linked_product_trace (site : ProductSite) {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = powerBase base + BitVec.ofNat 64 site.offset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (powerExec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) authority)
    (product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s)
    (productExec : CodeAuthority mulInstructions (multiplyAddress base) authority)
    (entryGrants : DataGrants authority site.callCode s)
    (entered : ProductEntry site base s)
    (inputs : Inputs (site.callee s) (multiplyAddress base))
    (grants : CallGrants authority (multiplyAddress base) (site.callee s))
    (alive : (site.result s).ms = none) :
    LinkedReplay base authority s (site.events s) (site.result s) := by
  have first := site.entry_replay pc code powerExec entryGrants entered.live
  have body := first.keeps_code productExec product
  have inner := multiply_replays (site.callee s) entered.pc body productExec inputs grants alive
  exact first.append inner

theorem ProductSite.linked_product (site : ProductSite) {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = powerBase base + BitVec.ofNat 64 site.offset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (powerExec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) authority)
    (product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s)
    (productExec : CodeAuthority mulInstructions (multiplyAddress base) authority)
    (entryGrants : DataGrants authority site.callCode s)
    (entered : ProductEntry site base s)
    (inputs : Inputs (site.callee s) (multiplyAddress base))
    (grants : CallGrants authority (multiplyAddress base) (site.callee s))
    (alive : (site.result s).ms = none) :
    ∃ events, LinkedReplay base authority s events (site.result s) ∧ events.length = 4 + program.length := by
  have count : ∀ (ops : List Instr) (s : Cpu), (Crypto.Kzg.FrMul.X86_64.observe ops s).length = ops.length := by
    intro ops s
    induction ops generalizing s with
    | nil => rfl
    | cons op tail ih =>
      simp only [Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]
  have size : (publicEvents site.callCode s).length = 4 := by cases site <;> rfl
  exact ⟨_, site.linked_product_trace pc code powerExec product productExec entryGrants entered inputs grants alive,
    by rw [ProductSite.events, List.length_append, size, count]⟩

end Crypto.Kzg.FrInverse.X86_64
