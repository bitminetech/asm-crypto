import Proofs.KzgVerifyBlobKzgProof.X86Decide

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

variable {c : Phase}

open Wrapper (tested testLog failurePC)

def Branches (base : Address) :=
  ∀ c : Phase, c ≠ .verify → canonical (base + BitVec.ofNat 64 (failurePC c)) = true


theorem Resumed.branch (p : Entry l v base fast auth a) (h : Resumed l v base a s c) (targets : Branches base) :
    LinkedReplay (profileWrapperFamily fast base) auth s (testLog c s) (tested c s) :=
  Wrapper.test_linked c h.localTest h.pc h.regs.live (p.image _ h.step.trail.toEffect) p.code
    (targets c h.localTest)

theorem Resumed.branch_pair (p : Entry l v base fast auth a) (q : Entry l v base fast right b)
    (h : Resumed l v base a s c) (g : Resumed l v base b t c) (targets : Branches base) :
    ∃ e, List.length e = 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (tested c s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (tested c t) := by
  have eq : (testLog c s) = (testLog c t) := by
    rw [testLog,testLog,h.pc,g.pc]
  exact ⟨testLog c s,by cases c <;> rfl,h.branch p targets,by rw [eq];exact g.branch q targets⟩

#print axioms Resumed.branch
#print axioms Resumed.branch_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
