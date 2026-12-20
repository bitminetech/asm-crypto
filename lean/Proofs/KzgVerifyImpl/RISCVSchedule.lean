import Proofs.KzgVerifyImpl.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}


open Crypto.KzgVerifyImpl.Image
variable {x : Log}

structure Images (base : Addr) (sc : BorrowScope) : Prop where
  pair : ∀ s : CPU, s.pc = base + BitVec.ofInt 64 CallSite.pairing.delta →
    BlsPairingCheck.RISCV64.Placement s sc

theorem regular_path (path : Walk s e t) (p : Grants sc base s) :
    Realized ctx s (Crypto.BlsFp12Frobenius.RISCV64.nativeEvents e) t ∧ Grants sc base t :=
  ⟨.regular path p,p.keep path.stable.permissions⟩

theorem Journey.realize (path : Journey base sc s x t)
    (sites : Images base sc) (p : Grants sc base s) : Realized ctx s x t ∧ Grants sc base t := by
  induction path with
  | wrapper code run => exact regular_path (wrapper_walk run ⟨code.bytes,p.executable⟩) p
  | neg code _ run => exact regular_path (negate_walk code run) p
  | @canon s t e v cpu run =>
    subst s
    exact regular_path (canon_walk v run) p
  | mulP site code _ run => exact ⟨.mulP p code site.executable run,p.keep (funext run.keeps_permissions)⟩
  | addP code _ run => exact regular_path (addP_walk run (fun i => ⟨code.image i,code.exec i⟩)) p
  | flip code _ _ run => exact regular_path (flip_walk code run) p
  | mulQ site code _ run => exact ⟨.mulQ p code site.exec run,p.keep (funext run.keeps_permissions)⟩
  | addQ _ run =>
    obtain ⟨c,rfl,r⟩ := run
    exact regular_path (addQ_walk r (fun i => ⟨c.placed.image i,c.placed.exec i⟩)) p
  | pairing pc run _ =>
    exact ⟨.pairing run (sites.pair _ pc),p.keep (funext run.permissions)⟩
  | append _ _ ih jh =>
    obtain ⟨first,next⟩ := ih p
    obtain ⟨second,finish⟩ := jh next
    exact ⟨first.append second,finish⟩

#print axioms regular_path
#print axioms Journey.realize

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
