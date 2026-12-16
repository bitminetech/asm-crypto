import Proofs.KzgEvaluate.RISCVHitPath
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

abbrev Resolved := Answer

def shortExit (s : CPU) := execute hitExit s
def shortEvents (s : CPU) := observations hitExit s

theorem Selected.exit {es : List (List Access)} (h : Selected c s u i es)
    (ans : residue (view s) (slot c.req.input i).base = FrInverse.encodeValue (c.req.answer (view c.entry))) :
    c.Path u (shortEvents u) (shortExit u) ∧ Answer c (shortExit u) := by
  have r := h.running
  have a := r.active.ready
  have eq : shortExit u = u.advance 204 := by rw [shortExit,hitExit_bytes];rfl
  have p : c.Path u (shortEvents u) (shortExit u) := by
    refine embed_main (fragment_replay (fragment _ _ _ fragments.hitExitOK) h.pc a.main a.exec ?_)
    rw [hitExit_bytes];exact ⟨rfl,trivial⟩
  have m : (shortExit u).mem = u.mem := by rw [eq];rfl
  have regs : Registers c.entry (shortExit u) := by
    rw [eq]
    obtain ⟨f,g,h,i,j,k,l⟩ := r.regs
    exact ⟨f,g,h,i,j,k,l⟩
  refine ⟨p,⟨⟨r.active.same p m,regs⟩,?_⟩,?_⟩
  · rw [eq,CPU.advance,h.pc];simp only [BitVec.add_assoc];rfl
  · unfold view;rw [m];exact h.result.trans ans

theorem short_public {es : List (List Access)} (h : Selected c s u i es) (g : Selected d t v i es)
    (same : Public c d) :
    shortEvents u = shortEvents v ∧ (shortEvents u).length ≤ 1 := by
  have pc : u.pc = v.pc := by rw [h.pc,g.pc,same.base]
  rw [shortEvents,shortEvents,hitExit_bytes]
  change [[Access.fetch u.pc 2]] = [[Access.fetch v.pc 2]] ∧ 1 ≤ 1
  rw [pc]
  exact ⟨rfl,le_rfl⟩

end Crypto.Kzg.Evaluate.RISCV64
