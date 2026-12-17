import Proofs.KzgFk20.ARMPlatform
import Proofs.KzgComputeCells.ARMExtendRun
import Proofs.KzgFk20.ARMGate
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
open Crypto.BlsG1Compress.ARM64 (Platform)

structure Boundary (rom : Region → Prop) (w : Session) (b : Bool) (s : State) : Prop where
  separate : ∀ p, (w.area rom).shared p → ¬(w.area rom).exclusive p

structure Entered (rom : Region → Prop) (w : Session) (b : Bool) (s : State) (env : Ambient rom w)
    (events : Events) (u : State) : Prop where
  path : LinkedSchedule (imageAt w.base) env.schedule 0 s events u
  allowed : Allowed rom w events
  platform : Platform s u
  gate : AtGate rom w b s u

theorem Admission.enter (c : Admission rom w b st s) (d : Boundary rom w b s)
    (env : Ambient rom w)  :
    ∃ u, Entered rom w b s env (w.startEvents (borrow rom w s)) u := by
  have p := c.opened.path

  have allowed := p.borrowed_accesses (view_scoped (w.area rom) s.mem)
  obtain ⟨full,q,seen,outside⟩ := restore_linked_path (scope := w.area rom) p s rfl
  obtain ⟨u,path,cpu,mem⟩ := scheduled_owned q allowed env.schedule 0 s rfl (fun _ _ => rfl)
  have reg (i : Reg) : u.readReg64 i = full.readReg64 i := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 i) cpu).symm
  have plat := path_platform q
  refine ⟨u,path,allowed,⟨fun i hi => (reg _).trans (plat.regs i hi),
    (congrArg State.vregs cpu).symm.trans plat.vectors,
    (congrArg State.fpsr cpu).symm.trans plat.fpsr,
    (congrArg State.tpidrEl0 cpu).symm.trans plat.threadPointer⟩,c.atGate ?_ ?_⟩
  · rw [seen]
    refine ⟨(congrArg State.pc cpu).symm,(congrArg State.sp cpu).symm,reg,
      (congrArg State.status cpu).symm,?_⟩
    intro ptr hp
    have cell : full.mem.cells ptr = u.mem.cells ptr := mem ptr hp
    change (restrictMem (w.area rom) u.mem).cells ptr = (restrictMem (w.area rom) full.mem).cells ptr
    simp only [restrictMem,cell]
  · exact fun ptr hp => (mem ptr (.inl hp)).symm.trans (outside ptr (d.separate ptr hp))

#print axioms Admission.enter

end Session

end Crypto.Kzg.Fk20.ARM64
