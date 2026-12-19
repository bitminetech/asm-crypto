import Proofs.KzgTrustedSetupOfBytes.ARMReturnTwo

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G2

open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Crypto.Baseline.Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)


variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG2Uncompress.ARM64

variable {m n₁ : State}

theorem together (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp) (sz : Sized v) (w : c.width = 96)
    (h : AtCall l base fast a s c i) (g : AtCall l base fast b t c i) (j : Landed l base fast a s m c i) (k : Landed l base fast b t n₁ c i) :
    SamePublic m n₁ := by
  have st : stack a = stack b := by unfold stack;rw [sp]
  have stk : m.sp = n₁.sp := by rw [j.sp,k.sp,st]
  have data := (encoding p h j sz w).trans (encoding q g k sz w).symm
  exact ⟨stk,j.input.trans k.input.symm,j.output.trans k.output.symm,j.link.trans k.link.symm,data⟩

theorem pair (p : Entry l base a) (q : Entry l base b) (sp : a.sp = b.sp) (sz : Sized v) (w : c.width = 96)
    (h : AtCall l base fast a s c i) (g : AtCall l base fast b t c i) (j : Landed l base fast a s m c i) (k : Landed l base fast b t n₁ c i)
    (left : ParserSite (target c base) m) (rightSite : ParserSite (target c base) n₁) :
    ∃ (e : List InstructionObservation) (u v₂ : State), e.length ≤ pairedBound ∧
      ParseRun (target c base) m e u ∧ ParseRun (target c base) n₁ e v₂ ∧
      Back l base fast a u c i ∧ Back l base fast b v₂ c i ∧ u.readReg64 .x0 = v₂.readReg64 .x0 := by
  have same := together p q sp sz w h g j k
  obtain ⟨e,u,v₂,bound,x,y,z,d⟩ :=
    parser_native (parser_call p j sz w left) (parser_call q k sz w rightSite) same
  refine ⟨e,u,v₂,bound,x,y,back p h j sz w x z,back q g k sz w y d,?_⟩
  exact z.status.trans ((congrArg BlsG2Uncompress.status
    ((encoding p h j sz w).trans (encoding q g k sz w).symm)).trans d.status.symm)

#print axioms together
#print axioms pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G2
