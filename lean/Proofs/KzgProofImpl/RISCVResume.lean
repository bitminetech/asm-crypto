import Proofs.KzgProofImpl.RISCVService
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
variable {c d : Context} {s t u v : CPU} {k : Edge} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

variable {es : List (List Access)}

theorem Pushed.resume (h : Pushed c k s u) (r : ChildReturn u t) (active : Active c t) :
    Running c t ∧ t.pc = Edge.link c.base k := by
  have g := h.start.regs
  have st := r.stack.trans (by rw [h.stack] : _ = c.frame.low)
  have regs : Registers c.entry t :=
    ⟨st,
      (r.dest.trans (h.same 9#5 (by decide))).trans g.settings,
      (r.source.trans (h.same 18#5 (by decide))).trans g.poly,
      (r.count.trans (h.same 19#5 (by decide))).trans g.z,
      (r.index.trans (h.same 20#5 (by decide))).trans g.work,
      (r.input.trans (h.same 21#5 (by decide))).trans g.proof,
      (r.output.trans (h.same 22#5 (by decide))).trans g.y⟩
  exact ⟨⟨active,regs⟩,r.pc.trans h.ret⟩


structure AfterHit (c : Context) (u : CPU) (i : Nat) : Prop where
  running : Running c u
  pc : u.pc = c.base + 230#64
  indexEq : u.reg 23#5 = BitVec.ofNat 64 i

theorem Transit.after_hit (a : Transit c .hit s u es) (hi : i < 4096)
    (idx : AtIndex c s i (scanChoice true))
    (r : ChildReturn u t) (active : Active c t)
    (same : ReturnFrame c.req c.frame (view s) (view t) (c.req.hit i).writable) :
    AfterHit c t i := by
  obtain ⟨run,pc⟩ := a.push.resume r active
  refine ⟨run,pc,?_⟩
  have h := a.start
  have cap := h.grant_length
  change s.mem.canWrite ((c.entry.reg 13#5) + 655360#64) 8 = true at cap
  have wk : s.reg 20#5 = c.entry.reg 13#5 := h.regs.work
  rw [← wk] at cap
  have e := hitArgs_effect s
  exact r.inverse.trans ((a.push.same 23#5 (by decide)).trans (e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans idx.indexEq))

def skipped (s : CPU) := execute skip s
def skipEvents (s : CPU) := observations skip s

theorem AfterHit.next (h : AfterHit c u i) :
    c.Path u (skipEvents u) (skipped u) ∧ AtIndex c (skipped u) i (tickAt true) ∧ view (skipped u) = view u := by
  have r := h.running
  have a := r.active.ready
  have eq : skipped u = u.advance 36 := by rw [skipped,skip_bytes];rfl
  have p : c.Path u (skipEvents u) (skipped u) := by
    refine embed_main (fragment_replay (fragment _ _ _ fragments.skipOK) h.pc a.main a.exec ?_)
    rw [skip_bytes];exact ⟨rfl,trivial⟩
  have m : (skipped u).mem = u.mem := by rw [eq];rfl
  have regs : Registers c.entry (skipped u) := by
    rw [eq]
    obtain ⟨f,g,h,i,j,k,l⟩ := r.regs
    exact ⟨f,g,h,i,j,k,l⟩
  refine ⟨p,⟨⟨r.active.same p m,regs⟩,?_,?_⟩,?_⟩
  · rw [eq,CPU.advance,h.pc];simp only [BitVec.add_assoc];rfl
  · rw [eq];exact h.indexEq
  · unfold view;rw [m]

theorem skip_public (h : AfterHit c u i) (g : AfterHit d v i)
    (same : Public c d) :
    skipEvents u = skipEvents v ∧ (skipEvents u).length ≤ 1 := by
  have pc : u.pc = v.pc := by rw [h.pc,g.pc,same.base]
  rw [skipEvents,skipEvents,skip_bytes]
  change [[Access.fetch u.pc 2]] = [[Access.fetch v.pc 2]] ∧ 1 ≤ 1
  rw [pc]
  exact ⟨rfl,le_rfl⟩

end Crypto.Kzg.ProofImpl.RISCV64
