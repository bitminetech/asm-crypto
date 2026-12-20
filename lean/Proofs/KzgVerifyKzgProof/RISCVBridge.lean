import Proofs.KzgVerifyKzgProof.RISCVJourney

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


theorem PointExit.run {es : List KzgValidateG1.RISCV64.Event}
    (h : Launched l v base a s c) (which : c.point) (live : Live sc m s x)
    (path : PointExit l v base a c ctx tick m s x es n t y) :
    Run base ctx tick m s x (es.map Point.row) n t y :=
  ⟨.point c which (live.agree.pc.symm.trans h.pc) path.path path.patch,path.live,path.system,path.rights⟩

theorem wrapper_pair (p : Program l v base sc a) (q : Program l v base sc b)
    (xs : Effect l v (stack a) (memory a) (memory s))
    (xt : Effect l v (stack b) (memory b) (memory t))
    (i : Replay base s ops u) (j : Replay base t ops z)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    ∃ d r k o, Run base left tick m s x (nativeEvents ops) d u r ∧
      Run base right tick n t y (nativeEvents ops) k z o := by
  obtain ⟨d,r,one⟩ := Local.follow p xs (.wrapper i) lx left tick
  obtain ⟨k,o,two⟩ := Local.follow q xt (.wrapper j) ly right tick
  exact ⟨d,r,k,o,one,two⟩

theorem Before.start (p : Program l v base sc a) (q : Program l v base sc b) (same : Same a b)
    (h : Before l v base a s c) (g : Before l v base b t c)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    ∃ e d u r k z o, List.length e ≤ 6 ∧ Run base left tick m s x e d u r ∧
      Run base right tick n t y e k z o ∧ Launched l v base a u c ∧ Launched l v base b z c := by
  obtain ⟨e,u,z,len,i,j,a1,a2⟩ := h.paired p.setup.decoder.rights q.setup.decoder.rights same g
  obtain ⟨d,r,k,o,one,two⟩ := wrapper_pair p q h.step.trail.toEffect g.step.trail.toEffect i j lx ly left right tick
  exact ⟨_,d,u,r,k,z,o,by simpa only [nativeEvents,List.length_map] using len,one,two,a1,a2⟩

noncomputable def decodeBound := KzgValidateG1.RISCV64.instructionBound + Crypto.Kzg.FrFromBytes.RISCV64.stepBound

theorem Launched.decode (p : Program l v base sc a) (q : Program l v base sc b) (same : Same a b)
    (h : Launched l v base a s c) (g : Launched l v base b t c) (which : c.point ∨ c.scalar)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    ∃ e d u r k z o, List.length e ≤ decodeBound ∧ Run base left tick m s x e d u r ∧
      Run base right tick n t y e k z o ∧ Resumed l v base a u c ∧ Resumed l v base b z c := by
  rcases which with point | scalar
  · obtain ⟨e,d,k,u,r,z,o,len,i,j⟩ := h.point_pair p.setup.decoder q.setup.decoder g point same lx ly
      (p.placement h point lx.agree) (q.placement g point ly.agree) left right tick
    refine ⟨_,d,u,r,k,z,o,?_,i.run h point lx,j.run g point ly,i.progress,j.progress⟩
    rw [List.length_map]
    exact len.trans (Nat.le_add_right _ _)
  · obtain ⟨e,u,z,w,f,len,i,j,a1,a2⟩ := h.scalar_pair p.setup.decoder q.setup.decoder g scalar same
    obtain ⟨d,r,one⟩ := Local.follow p h.step.trail.toEffect (.scalar c scalar w i) lx left tick
    obtain ⟨k,o,two⟩ := Local.follow q g.step.trail.toEffect (.scalar c scalar f j) ly right tick
    refine ⟨_,d,u,r,k,z,o,?_,one,two,a1,a2⟩
    rw [nativeEvents,List.length_map]
    exact len.trans (Nat.le_add_left _ _)

#print axioms PointExit.run
#print axioms wrapper_pair
#print axioms Before.start
#print axioms Launched.decode

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
