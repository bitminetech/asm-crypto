import Proofs.KzgFk20.RISCVSections
import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVCompressActual
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.ExtendedCells.RISCV64 (coeff poly output table scope fixedRegion constants)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.RISCV64 (nested nested_holds history_keeps history_permissions history_readable)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.SailPort

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64.SailPort

open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsSkToPk.RISCV64 (shifted restrictSchedule)
variable {entry serial actual physical out : CPU} {env : Ambient rom w} {tick : Nat}
variable {board₀ last : Machine}

theorem Walk.advances (d : Boundary rom w b entry) (held : Protected rom w entry)
    (p : w.Walk b s es t) : Advances env entry s es t := by
  induction p with
  | nil =>
    intro tick serial actual j seen same start board initial
    exact ⟨j,serial,actual,.nil ..,fun _ h => False.elim (List.not_mem_nil h),seen,same,
      fun _ _ => rfl,fun _ _ => rfl,initial,fun _ _ => rfl⟩
  | main p => exact main_advances held p
  | linear h p => exact Advances.append d (main_advances held h.path) (linear_advances held _ h.pc p.path)
  | roots h p => exact Advances.append d (main_advances held h.path) (roots_advances held p.path)
  | fft h p => exact Advances.append d (main_advances held h.path) (fft_advances held _ h.pc p.path)
  | reversal h p => exact Advances.append d (main_advances held h.path) (reverse_advances held p.path)
  | compress h p => exact Advances.append d (main_advances held h.path) (compress_advances p)
  | append _ _ p q => exact Advances.append d p q

structure Outcome (rom : Region → Prop) (w : Session) (st : TrustedSetup) (s t : CPU) : Prop where
  output : w.req.Result st (view s) (view t)
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r
  frame : ∀ p, (w.area rom).shared p → (view t).cells p = (view s).cells p

theorem realize (c : Admission rom w b st s) (d : Boundary rom w b s)
    (held : Protected rom w s) (env : Ambient rom w) (tick : Nat)
    (frame : ∀ p, (w.area rom).shared p → (view u).cells p = (view s).cells p)
    (plat : ∀ r, r = 3#5 ∨ r = 4#5 → u.reg r = s.reg r)
    (board : ScalarBoard board₀) (initial : StateAgrees board₀ u)
    (suffix : c.origin.Suffix st (borrow rom w u) t es) :
    ∃ last out, FinalPath env tick board₀ u es last out ∧ Allowed rom w es ∧ Outcome rom w st s out ∧
      StateAgrees last out ∧ SystemRegistersAgree board₀ last := by
  have start : SameImage rom s u := fun r h p hp => frame p (.inr ⟨r,h,hp⟩)
  have go : Advances env s (borrow rom w u) es t := Walk.advances d held suffix.path
  obtain ⟨last,full,out,a⟩ := go tick rfl (BorrowAgreement.refl _ _) start board initial
  have reg (r) : out.reg r = full.reg r := by simp only [CPU.reg,a.same.registers]
  have result := suffix.result
  rw [a.seen] at result
  refine ⟨last,out,a.path,a.allowed,⟨?_,a.same.pc.symm.trans result.pc,(reg _).trans result.stack,
    fun i => (reg _).trans (result.saved i),fun r hr => (reg r).trans ((a.fixed r hr).trans (plat r hr)),?_⟩,
    a.state,a.system⟩
  · have output : w.req.Result st (view (borrow rom w s)) (view (borrow rom w full)) := result.output
    rw [Request.Result,borrow_coefficients] at output
    apply Request.Result.transfer (n := view (borrow rom w full)) output w.layout.valid
    intro p hp
    have ow : (w.area rom).exclusive p := .inl hp
    exact (a.same.memory p (.inr ow)).symm.trans (owned_cell (s := full) ow).symm
  · exact fun p hp => (a.same.memory p (.inl hp)).symm.trans ((a.frame p (d.separate p hp)).trans (frame p hp))

#print axioms realize

end Session

end Crypto.Kzg.Fk20.RISCV64
