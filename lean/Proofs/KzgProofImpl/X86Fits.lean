import Proofs.KzgProofImpl.Fit
import Proofs.KzgProofImpl.X86Landed
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

variable {es : List (Event)}

theorem Transit.eval_child (a : Transit c .evaluate s u es) :
    Child c.frame (Evaluate.X86_64.layoutAt u) := by
  refine a.start.active.ready.layout.childStack 8 ?_ ?_ ?_ ?_
  · exact a.push.stack
  · change 520 + 8 ≤ 1488
    decide
  · change 64 + 48 ≤ 120
    decide
  · change (8 + 120) % 16 = 0
    decide

theorem Transit.eval_layout (a : Transit c .evaluate s u es) :
    Evaluate.Layout c.req.eval (Evaluate.X86_64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.eval_child
  exact l.eval_layout b (by change (120-48) % 8 = 0;decide)

theorem Transit.hit_child (a : Transit c .hit s u es) :
    Child c.frame (QuotientInDomain.X86_64.layoutAt u) := by
  refine a.start.active.ready.layout.childStack 8 ?_ ?_ ?_ ?_
  · exact a.push.stack
  · change 520 + 8 ≤ 1488
    decide
  · change 64 + 48 ≤ 120
    decide
  · change (8 + 120) % 16 = 0
    decide

theorem Transit.hit_layout (a : Transit c .hit s u es) (hi : i < 4096) :
    QuotientInDomain.Layout (c.req.hit i) (QuotientInDomain.X86_64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.hit_child
  exact l.hit_layout hi b (by change (120-48) % 8 = 0;decide)

theorem Transit.linear_child (a : Transit c .linear s u es) :
    ChildFit c.frame (G1Lincomb.X86_64.layoutAt u) := by
  refine a.start.active.ready.layout.fitStack 8 ?_ ?_ ?_ ?_
  · exact a.push.stack
  · change 1480 + 8 ≤ 1488
    decide
  · change 48 ≤ 88
    decide
  · change (8 + 88) % 16 = 0
    decide

theorem Transit.linear_layout (a : Transit c .linear s u es) :
    G1Lincomb.Enough c.req.combination (G1Lincomb.X86_64.layoutAt u) := by
  have l := a.start.active.ready.layout
  have b := a.linear_child
  exact ⟨l.linear_layout b.stack b.good b.area,by change 37160+32*4096 ≤ 168232;decide⟩

end Crypto.Kzg.ProofImpl.X86_64
