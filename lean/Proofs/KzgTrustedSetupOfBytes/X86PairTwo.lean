import Proofs.KzgTrustedSetupOfBytes.X86ReturnTwo

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G2

open Crypto.Baseline (Region)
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


variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG2Uncompress.X86_64
open Wrapper (target)

variable {m n₁ : Cpu}

theorem together (p : Entry l base fast auth a) (q : Entry l base fast right b) (sp : a.regs.get .rsp = b.regs.get .rsp) (sz : Sized v) (w : c.width = 96)
    (h : AtCall l base a s c i) (g : AtCall l base b t c i) (j : Landed l base fast a s m c i) (k : Landed l base fast b t n₁ c i) :
    CallerPublic m n₁ := by
  have st : stack a = stack b := by unfold stack;rw [sp]
  have stk : m.regs.get .rsp = n₁.regs.get .rsp := by rw [j.sp,k.sp,st]
  have data := (encoding p h j sz w).trans (encoding q g k sz w).symm
  exact ⟨stk,j.input.trans k.input.symm,j.output.trans k.output.symm,data⟩

theorem pair (p : Entry l base fast auth a) (q : Entry l base fast right b) (sp : a.regs.get .rsp = b.regs.get .rsp) (sz : Sized v) (w : c.width = 96)
    (h : AtCall l base a s c i) (g : AtCall l base b t c i) (j : Landed l base fast a s m c i) (k : Landed l base fast b t n₁ c i)
    (left : ParserSite fast (target c fast base) auth m) (rightSite : ParserSite fast (target c fast base) right n₁) :
    ∃ (e : List Event) (u v₂ : Cpu), e.length ≤ instructionBound fast ∧
      ParseRun fast (target c fast base) auth m e u ∧ ParseRun fast (target c fast base) right n₁ e v₂ ∧
      Back l base a u c i ∧ Back l base b v₂ c i ∧ u.regs.get .rax = v₂.regs.get .rax := by
  have same := together p q sp sz w h g j k
  obtain ⟨e,u,v₂,bound,x,y,z,d⟩ :=
    parser_native (parser_call p j sz w left) (parser_call q k sz w rightSite) same
  refine ⟨e,u,v₂,bound,x,y,back p h j sz w x z,back q g k sz w y d,?_⟩
  exact z.status.trans ((congrArg BlsG2Uncompress.status
    ((encoding p h j sz w).trans (encoding q g k sz w).symm)).trans d.status.symm)

#print axioms together
#print axioms pair

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages.G2
