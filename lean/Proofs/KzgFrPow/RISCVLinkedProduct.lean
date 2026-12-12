import Proofs.KzgFrPow.RISCVFragments
import Proofs.KzgFrPow.RISCVMultiplyLift

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants execute)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.Kzg.FrMul.RISCV64 (CallGrants program image_checked call_grants)

def ProductSite.callCode (site : ProductSite) := site.preparation ++ [site.call]

set_option maxRecDepth 8192 in
theorem ProductSite.call_checked (site : ProductSite) :
    checkFragment .power site.prepareOffset site.callCode = true := by
  cases site <;> decide +kernel

private theorem ProductSite.call_data (site : ProductSite) (s : CPU) :
    DataGrants site.callCode s := by
  cases site <;> exact ⟨rfl, rfl, rfl, rfl, trivial⟩

theorem ProductSite.entry_replay (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (code : LinkedCodeLoaded base s.mem)
    (executable : CodeGrants Routine.power.bytes (Routine.power.address base) s) :
    LinkedReplay base s (observations site.callCode s) (site.entered s) := by
  have started := fragment_replay site.call_checked pc code executable (site.call_data s)
  have entry : Crypto.Kzg.FrPow.RISCV64.run site.callCode s = site.entered s := by cases site <;> rfl
  rwa [entry] at started

theorem multiply_replays {base : Addr} (s : CPU)
    (pc : s.pc = Routine.multiply.address base) (code : LinkedCodeLoaded base s.mem)
    (exec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) s)
    (data : CallGrants s) :
    LinkedReplay base s (Crypto.Poly1305.RISCV64.observations program s) (execute program s) := by
  have here : s.pc = Routine.multiply.address base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, path⟩ := Crypto.Poly1305.RISCV64.fragment_replay image_checked here (code.bytes .multiply)
    exec (call_grants s data)
  exact path.observations_eq ▸ of_multiply code path

def ProductSite.events (site : ProductSite) (s : CPU) : List (List Access) :=
  observations site.callCode s ++ Crypto.Poly1305.RISCV64.observations program (site.entered s)

theorem ProductSite.linked_product_trace (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (code : LinkedCodeLoaded base s.mem)
    (executable : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (productExec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) (site.entered s))
    (data : CallGrants (site.entered s)) :
    LinkedReplay base s (site.events s) (site.result s) := by
  have first := site.entry_replay pc code executable
  have loaded := first.keeps_code code
  have target : (site.entered s).pc = Routine.multiply.address base := (site.entry s base pc).2.2.2.1
  have inner := multiply_replays (site.entered s) target loaded productExec data
  exact first.append inner

theorem ProductSite.linked_product (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (code : LinkedCodeLoaded base s.mem)
    (executable : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (productExec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) (site.entered s))
    (data : CallGrants (site.entered s)) :
    ∃ events, LinkedReplay base s events (site.result s) ∧ events.length = 4 + program.length := by
  have count : ∀ (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU),
      (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
    intro ops s
    induction ops generalizing s with
    | nil => rfl
    | cons op rest ih =>
      simp [Crypto.Poly1305.RISCV64.observations, ih]
  have size : (observations site.callCode s).length = 4 := by cases site <;> rfl
  exact ⟨site.events s, site.linked_product_trace pc code executable productExec data,
    by rw [ProductSite.events, List.length_append, size, count]⟩

end Crypto.Kzg.FrPow.RISCV64
