import Proofs.KzgVerifyBlobKzgProof.RISCVFinish

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {arg : VerifyImpl.Input}
variable {img : Crypto.Kzg.Challenge.RISCV64.Image}

open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
variable {e f : Log} {ops : Trace} {m n d : Machine} {x y u z r o : CPU}
  {ctx left right : Ambient sc} {tick limit : Nat}


def Continue (l : Layout) (v : Input) (base : Addr) (a b : CPU) (sc : BorrowScope) (c : Phase) (limit : Nat) :=
  ∀ {s t x y m n}, Before l v base a s c → Before l v base b t c →
    Live sc m s x → Live sc n t y → ∀ (left right : Ambient sc) (tick : Nat),
      Complete l v base a b left right tick m s x n t y limit

noncomputable def more (n : Nat) := 6 + (decodeBound + (1 + (16 + n)))

theorem Program.precede (p : Program img l v base sc a) (q : Program img l v base sc b) (same : Same a b)
    (c : Phase) (choice : c.point)
    (tail : Continue l v base a b sc c.next limit) :
    Continue l v base a b sc c (more limit) := by
  intro s t x y m n h g lx ly left right tick
  obtain ⟨e,d,u,r,k,z,o,len,i,j,a1,a2⟩ := h.start p q same g lx ly left right tick
  obtain ⟨f,d',u',r',k',z',o',size,i',j',h1,h2⟩ :=
    a1.decode p q same a2 choice i.live j.live left right (tick + e.length)
  obtain ⟨log,bound,one,two⟩ := h1.branch_pair p.setup.decoder.rights.entry q.setup.decoder.rights.entry h2
  obtain ⟨d₁,r₁,k₁,o₁,one',two'⟩ :=
    wrapper_pair p q h1.step.trail.toEffect h2.step.trail.toEffect one two
      i'.live j'.live left right (tick + e.length + f.length)
  have rest : Complete l v base a b left right (tick + e.length + f.length + (nativeEvents log).length)
      d₁ (Wrapper.tested c u') r₁ k₁ (Wrapper.tested c z') o₁ (16 + limit) := by
    by_cases ok : c.status v = 0
    · exact (tail (h1.advance ok) (h2.advance ok) one'.live two'.live left right _).weaken (Nat.le_add_left _ _)
    · exact (Rejected.complete p q same (h1.reject ok) (h2.reject ok)
        one'.live two'.live left right _).weaken (Nat.le_add_right _ _)
  have count : (nativeEvents log).length ≤ 1 := by rw [nativeEvents,List.length_map,bound]
  exact ((rest.prepend count one' two').prepend size i' j').prepend len i j

noncomputable def finalBound := 6 + (Crypto.Kzg.VerifyImpl.RISCV64.Stages.instructionBound + 16)

theorem Program.verify (p : Program img l v base sc a) (q : Program img l v base sc b) (same : Same a b) :
    Continue l v base a b sc .verify finalBound := by
  intro s t x y m n h g lx ly left right tick
  obtain ⟨e,d,u,r,k,z,o,len,i,j,a1,a2⟩ := h.start p q same g lx ly left right tick
  obtain ⟨f,u',z',size,w,g',h1,h2⟩ := a1.worker_pair p.setup.toSetup q.setup.toSetup a2 same
  obtain ⟨d',r',one⟩ := Local.follow p a1.step.trail.toEffect (.worker w) i.live left (tick + e.length)
  obtain ⟨k',o',two⟩ := Local.follow q a2.step.trail.toEffect (.worker g') j.live right (tick + e.length)
  have finish := h1.complete p q same h2 one.live two.live left right (tick + e.length + f.length)
  exact (finish.prepend size one two).prepend len i j

#print axioms Program.precede
#print axioms Program.verify

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
