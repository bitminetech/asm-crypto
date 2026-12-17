import Proofs.KzgG1Lincomb.RISCVLinks

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

open Session

open Crypto.Poly1305.RISCV64 (Replay)

inductive Walk (base : Address) : CPU → Events → CPU → Prop where
  | main {s t es} (p : Crypto.RISCV64.Linked.Replay (imagesAt base) s es t) : Walk base s es t
  | scalar {s t ops es} (p : Replay Crypto.Kzg.FrCanonical.riscvInstructions
      (receiver base .canonical) s ops es t) : Walk base s es t
  | field {s t ops es} (p : Replay Crypto.Kzg.FrMul.riscvInstructions
      (Crypto.Kzg.FrCanonical.RISCV64.multiplyBase (receiver base .canonical)) s ops es t) : Walk base s es t
  | add {s : CPU} {t es} (pc : s.pc = receiver base .sum) (p : Crypto.BlsG1Add.Standard.RISCV64.Path s s es t) : Walk base s es t
  | append {s t u es fs} (first : Walk base s es t) (last : Walk base t fs u) : Walk base s (es ++ fs) u

def network (w : Session) : Family w where
  path _ := Walk w.base
  embed := .main
  append := .append
  cost := price
  enough := enough

theorem connections (w : Session) : Links (network w) := by
  refine ⟨rfl,?_,?_⟩
  · intro b i es t h
    obtain ⟨_,_,_,p,rfl,rfl⟩ := h
    exact Walk.append (.append (.scalar p.wrapper) (.field p.inner)) (.scalar p.tail)
  · exact fun _ {_ _ _} pc p => Walk.add pc p

#print axioms connections

end Crypto.Kzg.G1Lincomb.RISCV64
