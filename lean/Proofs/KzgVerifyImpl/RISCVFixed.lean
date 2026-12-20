import Proofs.KzgVerifyImpl.RISCVFront
import Proofs.KzgVerifyImpl.RISCVPlatform
import Proofs.BlsG1Mul.RISCVStandardPlatform
import Proofs.BlsG1Add.RISCVStandardPlatform
import Proofs.BlsG2Add.RISCVPlatform

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}


open Crypto.Baseline (BorrowScope)
open Crypto.BlsXmd.RISCV64 (Plain)
open Crypto.Kzg.FrCanonical.RISCV64 (Invocation finished native_path result_of_schedule)

theorem canonical_fixed (v : Invocation base) : Plain v.cpu (finished v.cpu) := by
  obtain ⟨_,ret⟩ := v.native_mul
  obtain ⟨_,_,_,path⟩ := native_path v _ ret
  have result := result_of_schedule v path ret (Crypto.RISCV64.BorrowAgreement.refl _ _)
  exact ⟨result.fixed 3 (by decide),result.fixed 4 (by decide)⟩

theorem addQ_fixed {e} (p : AddQPath base s e t) : Plain s t := by
  obtain ⟨c,rfl,r⟩ := p
  have placed : Crypto.BlsG2Add.RISCV64.Placed (Crypto.BlsG2Add.RISCV64.clip c).cpu c.cpu :=
    ⟨c.placed.image,c.placed.exec,c.placed.even⟩
  exact ⟨r.platform placed _ (.inl rfl),r.platform placed _ (.inr rfl)⟩

theorem Journey.fixed {sc : BorrowScope} {e} (h : Journey base sc s e t) : Plain s t := by
  induction h with
  | wrapper code r => exact ⟨(r.platform code).1,(r.platform code).2⟩
  | @neg s t e _ done _ =>
    rw [done]
    unfold negRun Crypto.KzgFrNeg.RISCV64.run
    exact ⟨Crypto.KzgFrNeg.RISCV64.native_registers s 3 (by decide),
      Crypto.KzgFrNeg.RISCV64.native_registers s 4 (by decide)⟩
  | @canon s t e v cpu path =>
    obtain ⟨_,_,_,_,_,rfl⟩ := path
    subst_vars
    exact canonical_fixed v
  | mulP _ code _ r =>
    have keep := Crypto.BlsG1Mul.Standard.RISCV64.replay_platform _ _ _ r code
    exact ⟨keep _ (.inl rfl),keep _ (.inr rfl)⟩
  | addP code _ r => exact ⟨r.platform code _ (.inl rfl),r.platform code _ (.inr rfl)⟩
  | flip _ kept _ _ => exact ⟨kept _ (by decide),kept _ (by decide)⟩
  | mulQ _ code _ r =>
    have keep := Crypto.BlsG2Mul.Standard.RISCV64.replay_platform _ _ _ r code
    exact ⟨keep _ (.inl rfl),keep _ (.inr rfl)⟩
  | addQ _ r => exact addQ_fixed r
  | pairing _ _ z => exact ⟨z.platform.1,z.platform.2⟩
  | append _ _ a b => exact a.trans b

#print axioms canonical_fixed
#print axioms addQ_fixed
#print axioms Journey.fixed

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
