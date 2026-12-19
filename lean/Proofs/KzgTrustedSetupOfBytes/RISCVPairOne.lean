import Proofs.KzgTrustedSetupOfBytes.RISCVReturnOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1

open Crypto.Baseline (Region)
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


variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64

variable {m n₁ : CPU}

theorem together (p : Entry l base a) (q : Entry l base b) (sp : a.reg 2#5 = b.reg 2#5) (sz : Sized v) (w : c.width = 48)
    (h : AtCall l base a s c i) (g : AtCall l base b t c i) (j : Landed l base a s m c i) (k : Landed l base b t n₁ c i) :
    SamePublic m n₁ := by
  have st : stack a = stack b := by unfold stack;rw [sp]
  have stk : m.reg 2#5 = n₁.reg 2#5 := by rw [j.sp,k.sp,st]
  have data := (encoding p h j sz w).trans (encoding q g k sz w).symm
  exact ⟨stk,j.input.trans k.input.symm,j.output.trans k.output.symm,j.link.trans k.link.symm,data⟩

theorem pair (p : Entry l base a) (q : Entry l base b) (sp : a.reg 2#5 = b.reg 2#5) (sz : Sized v) (w : c.width = 48)
    (h : AtCall l base a s c i) (g : AtCall l base b t c i) (j : Landed l base a s m c i) (k : Landed l base b t n₁ c i)
    (left : ParserSite (target c base) m) (rightSite : ParserSite (target c base) n₁) :
    ∃ (e : List (List Access)) (u v₂ : CPU), e.length ≤ instructionBound ∧
      ParseRun (target c base) m e u ∧ ParseRun (target c base) n₁ e v₂ ∧
      Back l base a u c i ∧ Back l base b v₂ c i ∧ u.reg 10 = v₂.reg 10 := by
  have same := together p q sp sz w h g j k
  obtain ⟨e,u,v₂,bound,x,y,z,d⟩ :=
    parser_native (parser_call p j sz w left) (parser_call q k sz w rightSite) same
  refine ⟨e,u,v₂,bound,x,y,back p h j sz w x z,back q g k sz w y d,?_⟩
  exact z.status.trans ((congrArg BlsG1Uncompress.status
    ((encoding p h j sz w).trans (encoding q g k sz w).symm)).trans d.status.symm)

#print axioms together
#print axioms pair

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages.G1
