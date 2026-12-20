import Proofs.KzgVerifyBlobKzgProof.ARMParseRun
import Proofs.KzgVerifyBlobKzgProof.ARMEvalRun
import Proofs.KzgVerifyBlobKzgProof.ARMHashRun
import Proofs.KzgVerifyBlobKzgProof.ARMWorkerPair
import Proofs.KzgVerifyBlobKzgProof.ARMBranch
import Proofs.KzgVerifyBlobKzgProof.ARMBypass

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


variable {arg : VerifyImpl.Input}
variable {limit : Nat} {u z : State} {r : Route}

inductive Journey (base : Address) : State → List InstructionObservation → State → Prop where
  | wrapper {s e t} (path : LinkedExecution (imageAt base) s e t) : Journey base s e t
  | point {s e t} (c : Phase) (which : c.point)
    (path : LinkedExecution (KzgValidateG1.ARM64.imageAt (base + BitVec.ofInt 64 (delta c))) s e t) : Journey base s e t
  | arrange {s e t c} (path : CalcPath base c s e t) : Journey base s e t
  | parse {s e t} (r : Parsing base s e t) : Journey base s e t
  | hash {s e t} (r : Hashing base s e t) : Journey base s e t
  | evaluate {s e t} (r : Evaluating base s e t) : Journey base s e t
  | worker {s e t} (path : Crypto.Kzg.VerifyImpl.ARM64.Stages.Journey (base + BitVec.ofInt 64 (delta .verify)) s e t) : Journey base s e t
  | append {s e t f u} (left : Journey base s e t) (right : Journey base t f u) :
      Journey base s (e ++ f) u

def Complete (l : Layout) (v : Input) (base : Address) (fast : Bool) (a b s t : State) (limit : Nat) : Prop :=
  ∃ e u z, List.length e ≤ limit ∧ Journey base s e u ∧ Journey base t e z ∧
    Outcome l v fast a u ∧ Outcome l v fast b z

theorem Complete.weaken {k : Nat} (h : Complete l v base fast a b s t limit) (le : limit ≤ k) :
    Complete l v base fast a b s t k := by
  obtain ⟨e,x,y,n,one,two,r,q⟩ := h
  exact ⟨e,x,y,n.trans le,one,two,r,q⟩

theorem Complete.prepend {k : Nat} {e : List InstructionObservation}
    (h : Complete l v base fast a b u z limit) (n : e.length ≤ k)
    (x : Journey base s e u) (y : Journey base t e z) :
    Complete l v base fast a b s t (k + limit) := by
  obtain ⟨f,d,w,m,one,two,r,q⟩ := h
  exact ⟨e ++ f,d,w,by rw [List.length_append];exact Nat.add_le_add n m,
    x.append one,y.append two,r,q⟩

theorem Closing.complete (p : Setup l v base fast a) (q : Setup l v base fast b) (same : Same a b)
    (h : Closing l v base fast r a s) (g : Closing l v base fast r b t) :
    Complete l v base fast a b s t 9 := by
  obtain ⟨e,n,x,y,one,two⟩ := close_pair p.decoder.rights.entry q.decoder.rights.entry h g same.link same.sp
  exact ⟨e,_,_,by rw [n];decide,.wrapper x,.wrapper y,one,two⟩

theorem Bypass.complete (p : Setup l v base fast a) (q : Setup l v base fast b) (same : Same a b)
    (h : Bypass l v base fast a s) (g : Bypass l v base fast b t) :
    Complete l v base fast a b s t 9 := by
  obtain ⟨e,n,x,y,one,two⟩ := bypass_pair p.decoder.rights.entry q.decoder.rights.entry h g same.link same.sp
  exact ⟨e,_,_,by rw [n];decide,.wrapper x,.wrapper y,one,two⟩

theorem Rejected.complete (p : Setup l v base fast a) (q : Setup l v base fast b) (same : Same a b)
    (h : Rejected l v base fast a s c) (g : Rejected l v base fast b t c) :
    Complete l v base fast a b s t 9 := by
  cases c with
  | commitment => exact Closing.complete p q same (r := .commitment) h g
  | proof => exact Closing.complete p q same (r := .proof) h g
  | parse | verify => exact False.elim h

#print axioms Complete.weaken
#print axioms Complete.prepend
#print axioms Closing.complete
#print axioms Bypass.complete
#print axioms Rejected.complete

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
