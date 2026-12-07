import Proofs.P256PointAffine.RISCVCallEntry
import Proofs.P256PointLoad.RISCVFieldEffect

namespace Crypto.P256.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants observations execute Op)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.RISCV64 (Operands FieldEffect fieldRun)
open Crypto.P256.ModPow.RISCV64 (lift_product)
open Crypto.P256.ModMul.RISCV64 (program CallGrants call_grants image_checked)

set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

def performed (i : ProductIndex) (s : CPU) : CPU := fieldRun .mul (entered i s)

def productEvents (i : ProductIndex) (s : CPU) : List (List Access) :=
  enteredEvents i s ++ observations program (entered i s)

private theorem lift_execute (ops : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

theorem linked_field_call {base : Addr} {s : CPU} (i : ProductIndex)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (images : Loaded (imagesAt base) s.mem)
    (parent : CodeGrants ((imagesAt base).bytes .wrapper) base s)
    (child : CodeGrants ((imagesAt base).bytes (.leaf .multiply))
      ((imagesAt base).address (.leaf .multiply)) s)
    (grants : CallGrants (entered i s))
    (inputs : Operands .mul (entered i s)) :
    ∃ words, Replay (imagesAt base) s (productEvents i s) (performed i s) ∧
      FieldEffect .mul (entered i s) (performed i s) words ∧
      (performed i s).pc = base + BitVec.ofNat 64 (callOffset i + 4) := by
  have before := entered_replay i site images parent
  have entry := entered_effect base i s site
  have childAddress := linked_multiplier base
  have pc : (entered i s).pc = (imagesAt base).address (.leaf .multiply) + BitVec.ofNat 64 0 := by
    rw [childAddress, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact entry.pc
  have allImages := before.keeps_code images
  have afterCode : Loaded (Crypto.P256.ModPow.RISCV64.imagesAt (powerBase base)) (entered i s).mem := by
    exact ⟨fun r => allImages.bytes (.leaf r), fun r => allImages.readOnly (.leaf r)⟩
  obtain ⟨events, body⟩ := Crypto.Poly1305.RISCV64.fragment_replay image_checked
    pc (allImages.bytes (.leaf .multiply)) (before.keeps_exec child) (call_grants _ grants)
  have result := embed_power (lift_product afterCode body)
  rw [body.observations_eq] at result
  have finalState : performed i s = execute program (entered i s) :=
    lift_execute program (entered i s)
  obtain ⟨words, effect⟩ := Crypto.P256.PointLoad.RISCV64.field_effect .mul (entered i s) inputs
  exact ⟨words, finalState ▸ before.append result, effect, effect.pc.trans entry.link⟩

end Crypto.P256.PointAffine.RISCV64
