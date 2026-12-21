import Proofs.KzgVerifyCellKzgProofBatch.RowPrefix
import Proofs.KzgRecoverCellsAndKzgProofs.ParseResult
import Proofs.KzgRecoverCellsAndKzgProofs.Frame

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3100000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Table
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion)
open CellRow (make)

structure ParseImpact (k : Stack) (d : Nat) (r : CellRow) (m n : Arm64.Memory) : Prop where
  small : d ≤ k.depth
  writes : ∀ q, ¬(stackRegion k.child d).Contains q → ¬k.returnSlot.Contains q →
    ¬r.poly.Contains q → n.cells q = m.cells q

structure Room (l : Layout) (v : Input) (k : Stack) : Prop where
  space : l.Space v k
  ready : Ready v

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory}
  {i j col d : Nat}

namespace ParseImpact

theorem outside (h : ParseImpact k d (make l v i) m n) (fits : k.fits) (q : Address)
    (stack : ¬k.full.Contains q) (out : ¬(make l v i).poly.Contains q) : n.cells q = m.cells q :=
  h.writes q (fun hit => stack (Stack.child_in fits h.small q hit))
    (fun hit => stack (Stack.link_in fits q hit)) out

theorem localFrame (h : ParseImpact k d (make l v i) m n) (space : l.Space v k)
    (ok : (make l v i).Valid) : Unchanged m n k.localFrame := by
  intro q hit
  exact h.writes q (fun z => Stack.child_local space.room h.small q ⟨z,hit⟩)
    (fun z => Stack.link_local space.room q ⟨z,hit⟩)
    (fun z => space.scratch q ⟨Stack.local_in space.room q hit,ok.buffer.inside q z⟩)

theorem data (h : ParseImpact k d (make l v i) m n) (space : l.Space v k)
    (ok : (make l v i).Valid) (data : l.Contents v m) : l.Contents v n := by
  apply data.keep space.valid
  · intro src q hit
    exact h.outside space.room q (fun z => space.inputs src q ⟨z,hit⟩)
      (fun z => (space.valid.fixed src).1 q ⟨hit,ok.buffer.inside q z⟩)
  · intro q hit
    have eq : regionSlice (l.scratch v) 0 8 = l.header := by simp [Layout.header,Layout.scratch,regionSlice]
    exact h.outside space.room q (fun z => space.scratch q ⟨z,space.valid.header_in q hit⟩)
      (fun z => ok.buffer.header q ⟨eq.symm ▸ hit,z⟩)

#print axioms outside
#print axioms localFrame
#print axioms data
end ParseImpact
end Crypto.Kzg.RecoverCellsAndKzgProofs.Table
