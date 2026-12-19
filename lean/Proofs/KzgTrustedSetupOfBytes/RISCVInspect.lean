import Proofs.KzgTrustedSetupOfBytes.RISCVBegin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

attribute [local irreducible] start prepared testedA testedB testedC

theorem Entry.first_base (p : Entry l base a) : (prepared a).reg 9 = l.lagrange.area.base := by
  exact p.lagrange

theorem Entry.first_run (p : Entry l base a) (pos : (prepared a).pc = base + 36#64) :
    Replay base (prepared a) (firstLog (prepared a)) (testedA a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (prepared a)) := by
    unfold prepared
    exact p.effect.effect _
  unfold testedA
  apply Wrapper.first_linked _ pos (p.image _ frame) (p.code _ frame)
  apply Wrapper.first_grants
  rw [p.first_base]
  exact retained_access frame.access _ p.lagrangeRead

theorem Entry.first_pair (p : Entry l base a) (q : Entry l base b)
    (pa : (prepared a).pc = base + 36#64) (pb : (prepared b).pc = base + 36#64) :
    ∃ e : List (List Access), e.length = 3 ∧
      Replay base (prepared a) e (testedA a) ∧ Replay base (prepared b) e (testedA b) := by
  have eq : firstLog (prepared a) = firstLog (prepared b) := by
    rw [firstLog,firstLog,pa,pb,p.first_base,q.first_base]
  exact ⟨_,rfl,p.first_run pa,by rw [eq]; exact q.first_run pb⟩

theorem Entry.middle_base (p : Entry l base a) : (testedA a).reg 18 = l.monomial.area.base := by
  simpa (config := {decide := true}) [testedA,firstTest,CPU.reg,CPU.put] using p.monomial

theorem Entry.middle_run (p : Entry l base a) (pos : (testedA a).pc = base + 48#64) :
    Replay base (testedA a) (middleLog (testedA a)) (testedB a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (testedA a)) := by
    unfold testedA prepared
    exact p.effect.effect _
  unfold testedB
  apply Wrapper.middle_linked _ pos (p.image _ frame) (p.code _ frame)
  apply Wrapper.middle_grants
  rw [p.middle_base]
  exact retained_access frame.access _ p.monomialRead

theorem Entry.middle_pair (p : Entry l base a) (q : Entry l base b)
    (pa : (testedA a).pc = base + 48#64) (pb : (testedA b).pc = base + 48#64) :
    ∃ e : List (List Access), e.length = 2 ∧
      Replay base (testedA a) e (testedB a) ∧ Replay base (testedA b) e (testedB b) := by
  have eq : middleLog (testedA a) = middleLog (testedA b) := by
    rw [middleLog,middleLog,pa,pb,p.middle_base,q.middle_base]
  exact ⟨_,rfl,p.middle_run pa,by rw [eq]; exact q.middle_run pb⟩

theorem Entry.last_base (p : Entry l base a) : (testedB a).reg 19 = l.second.area.base := by
  simpa (config := {decide := true}) [testedB,middleTest,testedA,firstTest,CPU.reg,CPU.put] using p.second

theorem Entry.last_run (p : Entry l base a) (pos : (testedB a).pc = base + 56#64) :
    Replay base (testedB a) (lastLog (testedB a)) (testedC a) := by
  have frame : Effect l.out (stack a) (memory a) (memory (testedB a)) := by
    unfold testedB testedA prepared
    exact p.effect.effect _
  unfold testedC
  apply Wrapper.last_linked _ pos (p.image _ frame) (p.code _ frame)
  apply Wrapper.last_grants
  rw [p.last_base]
  exact retained_access frame.access _ p.secondRead

theorem Entry.last_pair (p : Entry l base a) (q : Entry l base b)
    (pa : (testedB a).pc = base + 56#64) (pb : (testedB b).pc = base + 56#64) :
    ∃ e : List (List Access), e.length = 4 ∧
      Replay base (testedB a) e (testedC a) ∧ Replay base (testedB b) e (testedC b) := by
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

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
