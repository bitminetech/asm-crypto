import Proofs.KzgProofImpl.Fit
import Proofs.KzgProofImpl.RISCVLanded
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

variable {es : List (List Access)}

theorem Transit.eval_child (a : Transit c .evaluate s u es) :
    Child c.frame (Evaluate.RISCV64.layoutAt u) := by
  refine a.start.active.ready.layout.childStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using a.push.stack
  · change 800 + 0 ≤ 1616
    decide
  · change 64 + 112 ≤ 208
    decide
  · change (0 + 208) % 16 = 0
    decide

theorem Transit.eval_layout (a : Transit c .evaluate s u es) :
    Evaluate.Layout c.req.eval (Evaluate.RISCV64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.eval_child
  exact l.eval_layout b (by change (208-112) % 8 = 0;decide)

theorem Transit.hit_child (a : Transit c .hit s u es) :
    Child c.frame (QuotientInDomain.RISCV64.layoutAt u) := by
  refine a.start.active.ready.layout.childStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using a.push.stack
  · change 768 + 0 ≤ 1616
    decide
  · change 64 + 112 ≤ 176
    decide
  · change (0 + 176) % 16 = 0
    decide

theorem Transit.hit_layout (a : Transit c .hit s u es) (hi : i < 4096) :
    QuotientInDomain.Layout (c.req.hit i) (QuotientInDomain.RISCV64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.hit_child
  exact l.hit_layout hi b (by change (176-112) % 8 = 0;decide)

theorem Transit.linear_child (a : Transit c .linear s u es) :
    ChildFit c.frame (G1Lincomb.RISCV64.layoutAt u) := by
  refine a.start.active.ready.layout.fitStack 0 ?_ ?_ ?_ ?_
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] using a.push.stack
  · change 1616 + 0 ≤ 1616
    decide
  · change 112 ≤ 112
    decide
  · change (0 + 112) % 16 = 0
    decide

theorem Transit.linear_layout (a : Transit c .linear s u es) :
    G1Lincomb.Enough c.req.combination (G1Lincomb.RISCV64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.linear_child
  exact ⟨l.linear_layout b.stack b.good b.area,by change 37160+32*4096 ≤ 168232;decide⟩

end Crypto.Kzg.ProofImpl.RISCV64
