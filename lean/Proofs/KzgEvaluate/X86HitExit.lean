import Proofs.KzgEvaluate.X86HitPath
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

structure Resolved (c : Context) (s : Cpu) : Prop where
  atEnd : AtExit c s
  output : residue (view s) c.req.result = FrInverse.encodeValue (c.req.answer (view c.entry))

def shortExit (s : Cpu) := execute hitExit s
def shortEvents (s : Cpu) := parentTrace hitExit s

theorem Selected.exit {es : List (Event)} (h : Selected c s u i es)
    (ans : residue (view s) (slot c.req.input i).base = FrInverse.encodeValue (c.req.answer (view c.entry))) :
    c.Path u (shortEvents u) (shortExit u) ∧ Resolved c (shortExit u) := by
  have r := h.running
  have a := r.active.ready
  have eq : shortExit u = u.setRip (u.rip + 5#64 + 413#64) := by
    rw [shortExit,hitExit_bytes]
    simp only [hitExitOps,execute,List.foldl_cons,List.foldl_nil]
    rw [step_jmp_rel _ r.live (by
      rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]
      exact (a.rights.code 641 (by cases c.adx <;> decide +kernel)).1)]
    rfl
  have live : (shortExit u).ms = none := by rw [eq];exact r.live
  have p : c.Path u (shortEvents u) (shortExit u) := by
    refine Walk.main (fragment_replay (fragments _).hitExitOK h.pc a.code a.rights ?_ live)
    rw [hitExit_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩
  have m : view (shortExit u) = view u := by rw [eq];rfl
  have regs : Registers c.entry (shortExit u) := by
    rw [eq]
    obtain ⟨f,g,h,i,j,k,l⟩ := r.regs
    exact ⟨f,g,h,i,j,k,l⟩
  refine ⟨p,⟨⟨r.active.same p m,regs,live,r.mulCode,r.target,r.resume⟩,?_⟩,?_⟩
  · rw [eq,Cpu.setRip,h.pc];simp only [BitVec.add_assoc];rfl
  · rw [m];exact h.result.trans ans

theorem short_public {es : List (Event)} (h : Selected c s u i es) (g : Selected d t v i es)
    (same : Public c d) :
    shortEvents u = shortEvents v ∧ (shortEvents u).length ≤ 1 := by
  have pc : u.rip = v.rip := by rw [h.pc,g.pc,same.base]
  rw [shortEvents,shortEvents,hitExit_bytes]
  change [(u.rip,_,[])] = [(v.rip,_,[])] ∧ 1 ≤ 1
  rw [pc]
  exact ⟨rfl,le_rfl⟩

end Crypto.Kzg.Evaluate.X86_64
