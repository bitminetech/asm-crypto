import Proofs.KzgTrustedSetupOfBytes.X86Begin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start prepared testedA testedB testedC

theorem Entry.first_base (p : Entry l base fast auth a) : (prepared a).regs.get .rbx = l.lagrange.area.base := by
  exact p.lagrange

theorem Entry.first_run (p : Entry l base fast auth a) (pos : (prepared a).rip = base + 26#64) :
    LinkedReplay (profileWrapperFamily fast base) auth (prepared a) (firstLog (prepared a)) (testedA a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (prepared a)) := by
    unfold prepared
    exact p.effect.effect _
  unfold testedA
  have live : (prepared a).ms = none := by
    unfold prepared
    exact p.capture.live
  refine Wrapper.first_linked pos live (p.image _ frame) p.code ?_ ?_
  · intro access hit
    simp only [Wrapper.firstRows,p.first_base,List.flatten_cons,List.flatten_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    subst access
    exact p.lagrangeRead
  · rw [pos,BitVec.add_assoc]
    exact p.failed

theorem Entry.first_pair (p : Entry l base fast auth a) (q : Entry l base fast right b)
    (pa : (prepared a).rip = base + 26#64) (pb : (prepared b).rip = base + 26#64) :
    ∃ e : List Event, e.length = 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth (prepared a) e (testedA a) ∧ LinkedReplay (profileWrapperFamily fast base) right (prepared b) e (testedA b) := by
  have eq : firstLog (prepared a) = firstLog (prepared b) := by
    rw [firstLog,firstLog,pa,pb,p.first_base,q.first_base]
  exact ⟨_,rfl,p.first_run pa,by rw [eq]; exact q.first_run pb⟩

theorem Entry.middle_base (p : Entry l base fast auth a) : (testedA a).regs.get .rbp = l.monomial.area.base := by
  unfold testedA
  exact p.monomial

theorem Entry.middle_run (p : Entry l base fast auth a) (pos : (testedA a).rip = base + 40#64) :
    LinkedReplay (profileWrapperFamily fast base) auth (testedA a) (middleLog (testedA a)) (testedB a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (testedA a)) := by
    unfold testedA prepared
    exact p.effect.effect _
  unfold testedB
  have live : (testedA a).ms = none := by
    unfold testedA prepared
    exact p.capture.live
  refine Wrapper.middle_linked pos live (p.image _ frame) p.code ?_ ?_
  · intro access hit
    simp only [Wrapper.middleRows,p.middle_base,List.flatten_cons,List.flatten_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    subst access
    exact p.monomialRead
  · rw [pos,BitVec.add_assoc]
    exact p.failed

theorem Entry.middle_pair (p : Entry l base fast auth a) (q : Entry l base fast right b)
    (pa : (testedA a).rip = base + 40#64) (pb : (testedA b).rip = base + 40#64) :
    ∃ e : List Event, e.length = 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth (testedA a) e (testedB a) ∧ LinkedReplay (profileWrapperFamily fast base) right (testedA b) e (testedB b) := by
  have eq : middleLog (testedA a) = middleLog (testedA b) := by
    rw [middleLog,middleLog,pa,pb,p.middle_base,q.middle_base]
  exact ⟨_,rfl,p.middle_run pa,by rw [eq]; exact q.middle_run pb⟩

theorem Entry.last_base (p : Entry l base fast auth a) : (testedB a).regs.get .r12 = l.second.area.base := by
  unfold testedB testedA
  exact p.second

theorem Entry.last_run (p : Entry l base fast auth a) (pos : (testedB a).rip = base + 54#64) :
    LinkedReplay (profileWrapperFamily fast base) auth (testedB a) (lastLog (testedB a)) (testedC a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (testedB a)) := by
    unfold testedB testedA prepared
    exact p.effect.effect _
  unfold testedC
  have live : (testedB a).ms = none := by
    unfold testedB testedA prepared
    exact p.capture.live
  refine Wrapper.last_linked pos live (p.image _ frame) p.code ?_ ?_
  · intro access hit
    simp only [Wrapper.lastRows,p.last_base,List.flatten_cons,List.flatten_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    subst access
    exact p.secondRead
  · rw [pos,BitVec.add_assoc]
    exact p.failed

theorem Entry.last_pair (p : Entry l base fast auth a) (q : Entry l base fast right b)
    (pa : (testedB a).rip = base + 54#64) (pb : (testedB b).rip = base + 54#64) :
    ∃ e : List Event, e.length = 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth (testedB a) e (testedC a) ∧ LinkedReplay (profileWrapperFamily fast base) right (testedB b) e (testedC b) := by
  have eq : lastLog (testedB a) = lastLog (testedB b) := by
    rw [lastLog,lastLog,pa,pb,p.last_base,q.last_base]
  exact ⟨_,rfl,p.last_run pa,by rw [eq]; exact q.last_run pb⟩

#print axioms Entry.first_base
#print axioms Entry.first_run
#print axioms Entry.first_pair
#print axioms Entry.middle_base
#print axioms Entry.middle_run
#print axioms Entry.middle_pair
#print axioms Entry.last_base
#print axioms Entry.last_run
#print axioms Entry.last_pair

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
