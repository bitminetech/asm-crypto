import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationView
import Proofs.KzgComputeCells.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op)
open Crypto.Baseline (Address)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds Unwritten sail_keeps fft_keeps)
open private Crypto.Kzg.ComputeCells.RISCV64.wrap Crypto.Kzg.ComputeCells.RISCV64.liftPoly from Proofs.KzgComputeCells.RISCVFrame
open Crypto.Kzg.ComputeCells.RISCV64 (wrap liftPoly)

variable {base : Addr} {a b : FullCall base}
  {x : FullEnvironment base a.cpu} {y : FullEnvironment base b.cpu}
  {log : List (List Access)} {t : CPU}


variable {P : Addr → Prop} {env : MemorySchedule P} {s : CPU} {i : Nat} {m n : Machine} {p : Addr}

theorem opPermissions {α : Type} {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (path : OpSchedule project width apply observe env i m s log n t)
    (lift : ∀ a, ∃ op : Op, apply a = op.step ∧ observe a = op.accesses)
    (h : Holds env p) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @cons tick _ _ _ before _ a _ _ _ _ _ _ ih =>
    obtain ⟨op,step,_⟩ := lift a
    apply ih.trans
    rw [step,op.permissions]
    change (env.advance tick before).perm p = _
    rw [Arm64.Memory.perm,h tick before]
    rfl

theorem fftPermissions (path : Fft.RISCV64.SailRun base env i m s log n t)
    (h : Holds env p) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @cons tick _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    apply ih.trans
    rw [op.permissions]
    change (env.advance tick before).perm p = _
    rw [Arm64.Memory.perm,h tick before]
    rfl

theorem Scheduled.permissions {c : Call base} {e : Environment base c.cpu}
    (run : Scheduled c e log t) (h : Holds e.schedule p) : t.mem.perm p = c.cpu.mem.perm p := by
  cases run with
  | phases first root second bit third launch run path stable alive =>
    exact (fftPermissions path h).trans
       ((opPermissions third.ran wrap h).trans
        ((opPermissions bit.ran liftPoly h).trans
         ((opPermissions second.ran wrap h).trans
          ((opPermissions root.ran (fun x => ⟨x,rfl,rfl⟩) h).trans
           (opPermissions first.ran wrap h)))))

theorem Native.permissions (run : Native a x log t) (h : Holds x.schedule p) :
    t.mem.perm p = a.cpu.mem.perm p := by
  obtain ⟨before,inv,scale,rfl,⟨r⟩⟩ := run
  exact (opPermissions r.last.ran wrap h).trans
    ((opPermissions r.shift.path liftPoly h).trans
    ((opPermissions r.second.ran wrap h).trans
    ((opPermissions r.inverse.path wrap h).trans
    ((opPermissions r.first.ran wrap h).trans (r.early.permissions h)))))

#print axioms opPermissions
#print axioms fftPermissions
#print axioms Scheduled.permissions
#print axioms Native.permissions
end Crypto.Kzg.Interpolate.RISCV64
