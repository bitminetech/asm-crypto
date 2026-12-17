import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region)
namespace StatusSite
variable {s u : CPU} {base : Address} {b : Buffers} {stk : Region} {fixed : Region → Prop}

def branchWidth : StatusSite → Nat
  | .commit | .proof => 4
  | _ => 2

def events (c : StatusSite) (base _sp _word : Address) : Trace :=
  [[.fetch (c.call.link base) c.branchWidth]]

theorem events_equal (c : StatusSite) (base sp x y : Address) (_ok : x = 0 ↔ y = 0) :
    c.events base sp x = c.events base sp y := by
  rfl

theorem observed (c : StatusSite) (pc : s.pc = c.call.link base) :
    c.branch.trace s = c.events base (s.reg 2#5) (statusWord s) := by
  cases c with
  | commit =>
    rw [branch,Block.trace,Block.code,commitBad_bytes,events,← pc]
    rfl
  | indices =>
    rw [branch,Block.trace,Block.code,indicesBad_bytes,events,← pc]
    rfl
  | proof =>
    rw [branch,Block.trace,Block.code,proofBad_bytes,events,← pc]
    rfl
  | cell =>
    rw [branch,Block.trace,Block.code,cellBad_bytes,events,← pc]
    rfl
  | hash =>
    rw [branch,Block.trace,Block.code,hashBad_bytes,events,← pc]
    rfl

theorem checked (c : StatusSite) (ctx : IndexMark.Context base b stk fixed s)
    (pc : s.pc = c.call.link base) :
    ctx.Checked (c.events base (s.reg 2#5) (statusWord s)) (c.branch.eval s) := by
  have obs := c.observed pc
  rw [← obs]
  apply ctx.block (c.located pc)
  · cases c with
    | commit => rw [branch,Block.code,commitBad_bytes];exact ⟨rfl,trivial⟩
    | indices => rw [branch,Block.code,indicesBad_bytes];exact ⟨rfl,trivial⟩
    | proof => rw [branch,Block.code,proofBad_bytes];exact ⟨rfl,trivial⟩
    | cell => rw [branch,Block.code,cellBad_bytes];exact ⟨rfl,trivial⟩
    | hash => rw [branch,Block.code,hashBad_bytes];exact ⟨rfl,trivial⟩
  rw [obs,events]
  intro e seen a hit
  obtain rfl := List.mem_singleton.mp seen
  obtain rfl := List.mem_singleton.mp hit
  have len : 582 ≤ Crypto.Keccak256.byteLength riscvInstructions + 2 := by decide +kernel
  exact IndexMark.fetch (fun i hi => ctx.held i (Nat.lt_of_lt_of_le hi len))
    (c.call.offset+4) c.branchWidth (by cases c <;> decide +kernel)

#print axioms events_equal
#print axioms checked
end StatusSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
