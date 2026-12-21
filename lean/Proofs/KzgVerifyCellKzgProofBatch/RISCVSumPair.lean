import Proofs.KzgFft.RISCVReturned
import Proofs.KzgVerifyCellKzgProofBatch.TotalOperands
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumChild

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)

theorem path {b : Address} (d : Crypto.Kzg.FrAdd.RISCV64.Invocation b) :
    Replay FrAdd.riscvInstructions b d.cpu (observations Crypto.Kzg.FrAdd.RISCV64.code d.cpu)
      (Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code d.cpu) := by
  obtain ⟨entry,rights⟩ := Crypto.Kzg.FrAdd.RISCV64.Quotient.access d
  exact fragment_replay (bytes := FrAdd.riscvInstructions) (ops := Crypto.Kzg.FrAdd.RISCV64.code)
    Crypto.Kzg.FrAdd.RISCV64.checked_image (by simpa using d.pc) d.code entry rights

#print axioms path

attribute [local irreducible] args located launch result

theorem Site.paired (h : Site c l v p y u i s) (g : Site c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Run c s log ∧ Run c t log := by
  obtain ⟨a,b,d,sp,link⟩ := h.visit.fields
  obtain ⟨a',b',d',sp',link'⟩ := g.visit.fields
  rw [← h.machine] at a b d sp link
  rw [← g.machine] at a' b' d' sp' link'
  rw [same] at d sp
  have pc := h.child.pc.trans g.child.pc.symm
  have first := a.trans a'.symm
  have second := b.trans b'.symm
  have out := d.trans d'.symm
  have stackEq := sp.trans sp'.symm
  have ret := link.trans link'.symm
  have left := path h.child
  have right := path g.child
  have eq := Crypto.Kzg.FrAdd.RISCV64.public_trace (s := h.child.cpu) (t := g.child.cpu)
    ⟨pc,first,second,out,ret,stackEq⟩
  rw [← eq] at right
  rw [h.machine] at left
  rw [h.machine,g.machine] at right
  refine ⟨observations Crypto.Kzg.FrAdd.RISCV64.code (launch c s),⟨?_,observations_length _ _⟩,⟨?_,observations_length _ _⟩⟩
  · unfold result; exact left
  · unfold result; exact right

#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
