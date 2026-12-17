import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.ARMExtendRun
import Proofs.KzgFk20.ARMCombined
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.ARM64 (coeff poly output table scope fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.ARM64 (nested nested_holds history_keeps history_permissions history_readable)

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp12Mul.ARM64 (view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.BlsG1Compress.ARM64 (Platform platform_of_view platform_of_abi)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Protected (rom : Region → Prop) (w : Session) : Prop where
  code : ∀ r : Piece, ∀ i < (programs w.base r).code.length,
    (w.area rom).protected ((programs w.base r).base + BitVec.ofNat 64 i)

structure Outcome (rom : Region → Prop) (w : Session) (st : TrustedSetup) (s t : State) : Prop where
  output : w.req.Result st (view s) (view t)
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : Platform s t
  frame : ∀ p, (w.area rom).shared p → (view t).cells p = (view s).cells p

abbrev FinalPath (w : Session) (b : Bool) {rom : Region → Prop} (env : Ambient rom w) :=
  LinkedSchedule (programs w.base) env.schedule

theorem realize (c : Admission rom w b st s) (d : Boundary rom w b s)
    (held : Protected rom w) (env : Ambient rom w) (tick : Nat)
    (frame : ∀ p, (w.area rom).shared p → (view u).cells p = (view s).cells p)
    (plat : Platform s u) (live : u.status = .Running)
    (suffix : c.origin.Suffix st (borrow rom w u) t es) :
    ∃ out, w.FinalPath b env tick u es out ∧ Allowed rom w es ∧ Outcome rom w st s out := by
  have r := suffix.result
  have path : w.Walk b (borrow rom w u) es t := suffix.path

  obtain ⟨run,pf⟩ := path.combined live
  have access := run.borrowed_accesses (view_scoped (w.area rom) u.mem)
  obtain ⟨full,q,seen,outside⟩ := restore_linked_path (scope := w.area rom) run u rfl
  obtain ⟨out,walk,cpu,mem⟩ := scheduled_owned q access env.schedule tick u rfl (fun _ _ => rfl)
  rw [seen] at r pf
  have actual : Platform u full := platform_of_view (w.area rom) pf
  have reg (i : Reg) : out.readReg64 i = full.readReg64 i := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 i) cpu).symm
  have last : Platform u out := ⟨fun i hi => (reg _).trans (actual.regs i hi),
    (congrArg State.vregs cpu).symm.trans actual.vectors,
    (congrArg State.fpsr cpu).symm.trans actual.fpsr,
    (congrArg State.tpidrEl0 cpu).symm.trans actual.threadPointer⟩
  refine ⟨out,walk,access,?_,(congrArg State.pc cpu).symm.trans r.pc,
    (congrArg State.sp cpu).symm.trans r.stack,(congrArg State.status cpu).symm.trans r.live,
    fun i => (reg _).trans (r.saved i),plat.trans last,?_⟩
  · have output : w.req.Result st (view (borrow rom w s)) (view (borrow rom w full)) := r.output
    rw [Request.Result,borrow_coefficients] at output
    apply Request.Result.transfer (n := view (borrow rom w full)) output w.layout.valid
    intro p hp
    have ow : (w.area rom).exclusive p := .inl hp
    exact (mem p (.inr ow)).symm.trans (owned_cell (s := full) ow).symm
  · exact fun p hp => (mem p (.inl hp)).symm.trans ((outside p (d.separate p hp)).trans (frame p hp))

#print axioms realize

end Session

end Crypto.Kzg.Fk20.ARM64
