import Proofs.KzgVerifyBlobKzgProof.X86ParseRun
import Proofs.KzgVerifyBlobKzgProof.X86EvalRun
import Proofs.KzgVerifyBlobKzgProof.X86HashRun
import Proofs.KzgVerifyBlobKzgProof.X86WorkerPair
import Proofs.KzgVerifyBlobKzgProof.X86Branch
import Proofs.KzgVerifyBlobKzgProof.X86Bypass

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

open Wrapper (callPC returnPC delta target call callPush)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {arg : VerifyImpl.Input}
variable {limit : Nat} {u z : Cpu} {r : Route}

inductive Journey (base : Address) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | wrapper {s e t} (path : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Journey base auth s e t
  | point {s e t} (c : Phase) (which : c.point)
    (path : LinkedReplay (KzgValidateG1.X86_64.family hasADX (target c hasADX base)) (KzgValidateG1.X86_64.authority hasADX (target c hasADX base) s auth) s e t) : Journey base auth s e t
  | parse {s e t} (r : Parsing base auth s e t) : Journey base auth s e t
  | hash {s e t} (r : Hashing base auth s e t) : Journey base auth s e t
  | evaluate {s e t} (r : Evaluating base auth s e t) : Journey base auth s e t
  | worker {s e t arg} (l : VerifyImpl.Layout)
      (entry : Crypto.Kzg.VerifyImpl.X86_64.Stages.Entry l arg (target .verify hasADX base) hasADX auth s)
      (path : Crypto.Kzg.VerifyImpl.X86_64.Stages.Journey (target .verify hasADX base) auth s e t) : Journey base auth s e t
  | append {s e t f u} (left : Journey base auth s e t) (right : Journey base auth t f u) :
      Journey base auth s (e ++ f) u

def Complete (l : Layout) (v : Input) (base : Address) (auth : Authority) (a b s t : Cpu) (limit : Nat) : Prop :=
  ∃ e u z, List.length e ≤ limit ∧ Journey base auth s e u ∧ Journey base auth t e z ∧
    Outcome l v a u ∧ Outcome l v b z

theorem Complete.weaken {k : Nat} (h : Complete l v base auth a b s t limit) (le : limit ≤ k) :
    Complete l v base auth a b s t k := by
  obtain ⟨e,x,y,n,one,two,r,q⟩ := h
  exact ⟨e,x,y,n.trans le,one,two,r,q⟩

theorem Complete.prepend {k : Nat} {e : List Event}
    (h : Complete l v base auth a b u z limit) (n : e.length ≤ k)
    (x : Journey base auth s e u) (y : Journey base auth t e z) :
    Complete l v base auth a b s t (k + limit) := by
  obtain ⟨f,d,w,m,one,two,r,q⟩ := h
  exact ⟨e ++ f,d,w,by rw [List.length_append];exact Nat.add_le_add n m,
    x.append one,y.append two,r,q⟩

theorem Closing.complete (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b)
    (h : Closing l v base r a s) (g : Closing l v base r b t) :
    Complete l v base auth a b s t 9 := by
  obtain ⟨e,n,x,y,one,two⟩ := close_pair p.decoder.rights.entry q.decoder.rights.entry h g same.sp
  exact ⟨e,_,_,n.le,.wrapper x,.wrapper y,one,two⟩

theorem Bypass.complete (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b)
    (h : Bypass l v base a s) (g : Bypass l v base b t) :
    Complete l v base auth a b s t 9 := by
  obtain ⟨e,n,x,y,one,two⟩ := bypass_pair p.decoder.rights.entry q.decoder.rights.entry h g same.sp
  exact ⟨e,_,_,by rw [n];decide,.wrapper x,.wrapper y,one,two⟩

theorem Rejected.complete (p : Setup l v base auth a) (q : Setup l v base auth b) (same : Same a b)
    (h : Rejected l v base a s c) (g : Rejected l v base b t c) :
    Complete l v base auth a b s t 9 := by
  cases c with
  | commitment => exact Closing.complete p q same (r := .commitment) h g
  | proof => exact Closing.complete p q same (r := .proof) h g
  | parse | verify => exact False.elim h

#print axioms Complete.weaken
#print axioms Complete.prepend
#print axioms Closing.complete
#print axioms Bypass.complete
#print axioms Rejected.complete

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
