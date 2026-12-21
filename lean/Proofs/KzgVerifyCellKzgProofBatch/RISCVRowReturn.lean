import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

def next (r : Rows) (ok : Bool) : Nat :=
  if ok then (if r = .commitments then 250 else (site r).increment)
  else match r with
    | .commitments => 1374
    | .cells => Blocks.offset .restore
    | .proofs => 1378

structure Return (c : Context) (r : Rows) (ok : Bool) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset r .resultTest)
  image : Installed c s
  result : s.reg 10#5 = if ok then 0 else raw r

variable {c : Context} {s t : CPU} {r : Rows} {ok : Bool}

theorem Return.position (h : Return c r ok s) :
    (gated r s).pc = c.base + BitVec.ofNat 64 (next r ok) := by
  cases r <;> cases ok <;> simp (config := {decide := true})
    [gated,h.result,h.pc,raw,BitVec.add_assoc]

theorem gate_frame (r : Rows) (s : CPU) :
    let t := gated r s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.reg 10 = s.reg 10 ∧
    t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem Return.path (h : Return c r ok s) :
    Path c s (observations (resultTest r) s) (gated r s) := by
  rw [← gate]
  exact replay r .resultTest s h.pc h.image ⟨rfl,trivial⟩

theorem Return.paired (h : Return c r ok s) (g : Return c r ok t) :
    ∃ log, Path c s log (gated r s) ∧ Path c t log (gated r t) ∧ log.length = 1 := by
  have pc := h.pc.trans g.pc.symm
  have eq : observations (resultTest r) s = observations (resultTest r) t := by
    rw [gate_log,gate_log,pc]
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases r <;> rfl

#print axioms Return.position
#print axioms gate_frame
#print axioms Return.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
