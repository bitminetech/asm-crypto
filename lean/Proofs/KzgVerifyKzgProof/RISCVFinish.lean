import Proofs.KzgVerifyKzgProof.RISCVBridge

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {arg : VerifyImpl.Input}

open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
variable {e f : Log} {ops : Trace} {m n d : Machine} {x y u z r o : CPU}
  {ctx left right : Ambient sc} {tick limit : Nat}


def Complete (l : Layout) (v : Input) (base : Addr) (a b : CPU) (left right : Ambient sc)
    (tick : Nat) (m : Machine) (s x : CPU) (n : Machine) (t y : CPU) (limit : Nat) :=
  ∃ e d u r k z o, List.length e ≤ limit ∧ Run base left tick m s x e d u r ∧
    Run base right tick n t y e k z o ∧ Outcome l v a u ∧ Outcome l v b z

theorem Complete.weaken {size : Nat} (h : Complete l v base a b left right tick m s x n t y limit)
    (le : limit ≤ size) : Complete l v base a b left right tick m s x n t y size := by
  obtain ⟨e,d,u,r,k,z,o,len,one,two,h,g⟩ := h
  exact ⟨e,d,u,r,k,z,o,len.trans le,one,two,h,g⟩

theorem Complete.prepend {k : Machine} {size : Nat}
    (h : Complete l v base a b left right (tick + e.length) d u r k z o limit)
    (len : e.length ≤ size) (i : Run base left tick m s x e d u r) (j : Run base right tick n t y e k z o) :
    Complete l v base a b left right tick m s x n t y (size + limit) := by
  obtain ⟨f,p,l1,r1,q,l2,r2,sz,one,two,w,g⟩ := h
  exact ⟨e ++ f,p,l1,r1,q,l2,r2,by rw [List.length_append];exact Nat.add_le_add len sz,
    i.append one,j.append two,w,g⟩

variable {short : Route}

theorem Closing.complete (p : Program l v base sc a) (q : Program l v base sc b) (same : Same a b)
    (h : Closing l v base short a s) (g : Closing l v base short b t)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    Complete l v base a b left right tick m s x n t y 16 := by
  obtain ⟨e,len,i,j,one,two⟩ := close_pair p.setup.decoder.rights.entry q.setup.decoder.rights.entry h g same.sp
  obtain ⟨d,r,k,o,a1,a2⟩ := wrapper_pair p q h.answer.effect g.answer.effect i j lx ly left right tick
  refine ⟨_,d,_,r,k,_,o,?_,a1,a2,one,two⟩
  rw [nativeEvents,List.length_map,len]

theorem Bypass.complete (p : Program l v base sc a) (q : Program l v base sc b) (same : Same a b)
    (h : Bypass l v base a s) (g : Bypass l v base b t)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    Complete l v base a b left right tick m s x n t y 16 := by
  obtain ⟨e,len,i,j,one,two⟩ := bypass_pair p.setup.decoder.rights.entry q.setup.decoder.rights.entry h g same.sp
  obtain ⟨d,r,k,o,a1,a2⟩ := wrapper_pair p q h.answer.effect g.answer.effect i j lx ly left right tick
  refine ⟨_,d,_,r,k,_,o,?_,a1,a2,one,two⟩
  rw [nativeEvents,List.length_map,len]
  decide

theorem Rejected.complete (p : Program l v base sc a) (q : Program l v base sc b) (same : Same a b)
    (h : Rejected l v base a s c) (g : Rejected l v base b t c)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    Complete l v base a b left right tick m s x n t y 16 := by
  cases c with
  | commitment => exact Closing.complete (short := .commitment) p q same h g lx ly left right tick
  | proof => exact Closing.complete (short := .proof) p q same h g lx ly left right tick
  | z | y => exact Bypass.complete p q same h g lx ly left right tick
  | verify => exact False.elim h

#print axioms Complete.weaken
#print axioms Complete.prepend
#print axioms Closing.complete
#print axioms Bypass.complete
#print axioms Rejected.complete

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
