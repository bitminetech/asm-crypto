import Proofs.KzgVerifyBlobKzgProof.X86Begin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start prepared testedA

theorem Entry.first_run (p : Entry l v base fast auth a) (pos : (prepared a).rip = base + 32#64) :
    LinkedReplay (profileWrapperFamily fast base) auth (prepared a) (firstLog (prepared a)) (testedA a) := by
  have frame : Effect l v (stack a) (memory a) (memory (prepared a)) := by
    unfold prepared
    exact p.effect.toEffect
  unfold testedA
  have live : (prepared a).ms = none := by
    unfold prepared
    exact p.capture.live
  refine Wrapper.first_linked pos live (p.image _ frame) p.code ?_ ?_
  · intro access hit
    simp only [Wrapper.firstRows,p.scratch,List.flatten_cons,List.flatten_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    subst access
    exact p.headerRead
  · rw [pos,BitVec.add_assoc]
    exact p.failed

theorem Entry.first_pair (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (pa : (prepared a).rip = base + 32#64) (pb : (prepared b).rip = base + 32#64) :
    ∃ e : List Event, e.length = 5 ∧
      LinkedReplay (profileWrapperFamily fast base) auth (prepared a) e (testedA a) ∧ LinkedReplay (profileWrapperFamily fast base) right (prepared b) e (testedA b) := by
  have eq : firstLog (prepared a) = firstLog (prepared b) := by
    rw [firstLog,firstLog,pa,pb,p.scratch,q.scratch]
  exact ⟨_,rfl,p.first_run pa,by rw [eq]; exact q.first_run pb⟩

#print axioms Entry.first_run
#print axioms Entry.first_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
