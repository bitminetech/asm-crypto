import Proofs.P256PointDouble.RISCVCallEntry
import Proofs.P256PointLoad.RISCVFieldEffect

namespace Crypto.P256.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Replay CodeGrants loaded)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.RISCV64 (Operands FieldEffect fieldCode fieldImage fieldRun field_effect field_replay)

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

def performed (i : CallIndex) (s : CPU) : CPU := fieldRun (operation i).kind (entered i s)

/-- Execute a linked RV64 call site's argument preparation and actual
    field arithmetic, with the leaf's grants for the resulting caller state. -/
theorem linked_field_call {base : Addr} {s : CPU} (i : CallIndex)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (parent : loaded image base s) (parentExec : CodeGrants image base s)
    (child : loaded (fieldImage (operation i).kind) (base + BitVec.ofInt 64 (target (operation i).kind)) (entered i s))
    (childExec : CodeGrants (fieldImage (operation i).kind) (base + BitVec.ofInt 64 (target (operation i).kind)) (entered i s))
    (grants : Crypto.AES128CTR.RISCV64.DataGrants (fieldCode (operation i).kind) (entered i s))
    (inputs : Operands (operation i).kind (entered i s)) :
    ∃ parentEvents childEvents words,
      Replay image base s (arguments (operation i) ++ [jump i]) parentEvents (entered i s) ∧
      Crypto.P256.ModAdd.RISCV64.Linked.Replay (fieldImage (operation i).kind)
        (base + BitVec.ofInt 64 (target (operation i).kind)) (entered i s) childEvents (performed i s) ∧
      FieldEffect (operation i).kind (entered i s) (performed i s) words ∧
      childEvents = Crypto.AES128CTR.RISCV64.observations (fieldCode (operation i).kind) (entered i s) ∧
      (performed i s).pc = base + BitVec.ofNat 64 (callOffset i + 4) := by
  obtain ⟨parentEvents, before⟩ := entered_replay i site parent parentExec
  have entry := entered_effect base i s site
  obtain ⟨words, effect⟩ := field_effect (operation i).kind (entered i s) inputs
  let childEvents := Crypto.AES128CTR.RISCV64.observations (fieldCode (operation i).kind) (entered i s)
  have after := field_replay entry.pc child childExec grants
  exact ⟨parentEvents, childEvents, words, before, after, effect, rfl, effect.pc.trans entry.link⟩

end Crypto.P256.PointDouble.RISCV64
