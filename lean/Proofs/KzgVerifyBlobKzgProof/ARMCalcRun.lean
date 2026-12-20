import Proofs.KzgVerifyBlobKzgProof.ARMCalcPair

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}


open Wrapper.Follow
variable {c : Calculation}

theorem CalcPath.append {e f} {x : State} (h : CalcPath base c s e t)
    (last : LinkedExecution (imageAt base) t f x) : CalcPath base c s (e ++ f) x := by
  cases h with
  | run first mid rest =>
    rw [List.append_assoc,List.cons_append]
    exact .run first mid (rest.append last)

theorem Calculate.paired (p : CalcGrants l v base a) (q : CalcGrants l v base b)
    (same : Same a b) (h : Calculate l v base fast a s c) (g : Calculate l v base fast b t c) :
    ∃ e x y, List.length e ≤ 10 ∧ CalcPath base c s e x ∧ CalcPath base c t e y ∧
      CalcLaunch l v base fast a x c ∧ CalcLaunch l v base fast b y c := by
  have eq : calcLog c s l.temp.base = calcLog c t l.temp.base := by
    rw [calcLog,calcLog,prefixLog,prefixLog,h.pc,g.pc,h.regs.sp,g.regs.sp]
    simp only [stack,Stack.body,same.sp]
  have left := h.args p
  have right := g.args q
  rw [← eq] at right
  have u : (calcLog c s l.temp.base).length = 7 := rfl
  have x := h.atCalc p.rights.entry
  have y := g.atCalc q.rights.entry
  obtain ⟨f,n,i,j⟩ := x.paired p.rights.entry q.rights.entry y same
  exact ⟨_,_,_,by rw [List.length_append,n,u];decide,left.append i,right.append j,
    x.launch,y.launch⟩

#print axioms CalcPath.append
#print axioms Calculate.paired

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
