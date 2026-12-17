import Proofs.KzgProofImpl.X86Service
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
variable {c d : Context} {s t u v : Cpu} {k : Edge} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

variable {es : List (Event)}

theorem Pushed.resume (h : Pushed c k s u) (r : ChildReturn u t) (active : Active c t) :
    Running c t ∧ t.rip = Edge.link c.base k := by
  have g := h.start.regs
  have st := r.stack.trans (by rw [h.stack,BitVec.sub_add_cancel] : _ = c.frame.low)
  have regs : Registers c.entry t :=
    ⟨st,
      (r.dest.trans (h.same .rbx (by decide))).trans g.settings,
      (r.source.trans (h.same .rbp (by decide))).trans g.poly,
      (r.count.trans (h.same .r12 (by decide))).trans g.z,
      (r.index.trans (h.same .r13 (by decide))).trans g.work,
      (r.input.trans (h.same .r14 (by decide))).trans g.proof,
      (r.output.trans (h.same .r15 (by decide))).trans g.y⟩
  exact ⟨⟨active,regs,r.live,h.start.mulCode,h.start.target,h.start.resume⟩,r.pc.trans h.ret⟩


structure AfterHit (c : Context) (u : Cpu) (i : Nat) : Prop where
  running : Running c u
  pc : u.rip = c.base + 288#64
  indexEq : index u = BitVec.ofNat 64 i

theorem Transit.after_hit (a : Transit c .hit s u es) (hi : i < 4096)
    (idx : AtIndex c s i (scanChoice true))
    (r : ChildReturn u t) (active : Active c t)
    (same : ReturnFrame c.req c.frame (view s) (view t) (c.req.hit i).writable) :
    AfterHit c t i := by
  obtain ⟨run,pc⟩ := a.push.resume r active
  refine ⟨run,pc,?_⟩
  have h := a.start
  have l := h.active.ready.layout
  have counter := space l
  refine Eq.trans (index_same l h.regs run.regs ?_) idx.indexEq
  intro p hp
  exact same.outside p (fun x => counter.above p ⟨x,hp⟩)
    (fun x => l.apart p (.inr (l.hit_writable hi x)) (counter.inside p hp))

def skipped (s : Cpu) := execute skip s
def skipEvents (s : Cpu) := parentTrace skip s

theorem AfterHit.next (h : AfterHit c u i) :
    c.Path u (skipEvents u) (skipped u) ∧ AtIndex c (skipped u) i (tickAt true) ∧ view (skipped u) = view u := by
  have r := h.running
  have a := r.active.ready
  have eq : skipped u = u.setRip (u.rip + 2#64 + 37#64) := by
    rw [skipped,skip_bytes]
    simp only [skipOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_jmp_rel _ r.live (by
      rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]
      exact (a.rights.code 327 (by cases c.adx <;> decide +kernel)).1)]
    rfl
  have live : (skipped u).ms = none := by rw [eq];exact r.live
  have p : c.Path u (skipEvents u) (skipped u) := by
    refine Walk.main (fragment_replay (fragments _).skipOK h.pc a.code a.rights ?_ live)
    rw [skip_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩
  have m : view (skipped u) = view u := by rw [eq];rfl
  have regs : Registers c.entry (skipped u) := by
    rw [eq]
    obtain ⟨f,g,h,i,j,k,l⟩ := r.regs
    exact ⟨f,g,h,i,j,k,l⟩
  refine ⟨p,⟨⟨r.active.same p m,regs,live,r.mulCode,r.target,r.resume⟩,?_,?_⟩,?_⟩
  · rw [eq,Cpu.setRip,h.pc];simp only [BitVec.add_assoc];rfl
  · rw [eq];exact h.indexEq
  · exact m

theorem skip_public (h : AfterHit c u i) (g : AfterHit d v i)
    (same : Public c d) :
    skipEvents u = skipEvents v ∧ (skipEvents u).length ≤ 1 := by
  have pc : u.rip = v.rip := by rw [h.pc,g.pc,same.base]
  rw [skipEvents,skipEvents,skip_bytes]
  change [(u.rip,_,[])] = [(v.rip,_,[])] ∧ 1 ≤ 1
  rw [pc]
  exact ⟨rfl,le_rfl⟩

end Crypto.Kzg.ProofImpl.X86_64
