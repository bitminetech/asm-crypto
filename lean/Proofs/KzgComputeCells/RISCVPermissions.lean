import Proofs.KzgComputeCells.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.ComputeCells.RISCV64
attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.callCode
open Crypto.RISCV64 (CPU Addr MemorySchedule Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op)
open private op_frame from Proofs.KzgFft.RISCVAmbient

variable {p : Addr} {es f : List (List Access)}

theorem sail_permissions {α : Type} {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU} {m n : Machine}
    (path : OpSchedule project width apply observe env tick m s es n out)
    (lift : ∀ a, ∃ op : Op, apply a = op.step ∧ observe a = op.accesses)
    (h : Holds env p) : out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @cons tick _ _ _ before _ a _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    obtain ⟨op,step,_⟩ := lift a
    have same : (apply a actual).mem.perm p = before.mem.perm p := by
      rw [step,op.permissions]
      change (env.advance tick before).perm p = _
      simp only [Arm64.Memory.perm,h tick before]
    exact ih.trans same

theorem fft_permissions {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {m n : Machine}
    (path : Fft.RISCV64.SailRun base env tick m s es n out)
    (h : Holds env p) : out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @cons tick _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    exact ih.trans ((op.permissions actual p).trans (by
      change (env.advance tick before).perm p = _
      simp only [Arm64.Memory.perm,h tick before]))

private theorem wrapPerm (x : Crypto.X25519.Invert.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core x,rfl,rfl⟩

private theorem liftPolyPerm (x : Crypto.Poly1305.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core (.core (.core x)),rfl,rfl⟩

open Crypto.Kzg.ExtendedCells.RISCV64 in
theorem sweep_permissions {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {i tick : Nat} {m n : Machine} (run : Sweep c env i tick m u es n out)
    (h : Holds env.schedule p) : out.mem.perm p = u.mem.perm p := by
  induction run with
  | nil => rfl
  | more _ head call child bump later ih =>
    exact (ih).trans ((sail_permissions bump.path wrapPerm h).trans
      ((sail_permissions child.path liftPolyPerm h).trans (sail_permissions head.path wrapPerm h)))

open Crypto.Kzg.ExtendedCells.RISCV64 in
theorem history_permissions {base : Addr} {a : Call base} {env : Environment base a.cpu} {out : CPU} {n : Machine}
    (run : History a env es n out) (h : Holds env.schedule p) :
    out.mem.perm p = a.cpu.mem.perm p := by
  induction run with
  | start first root =>
    exact (sail_permissions root.ran (fun x => ⟨x,rfl,rfl⟩) h).trans (sail_permissions first.ran wrapPerm h)
  | wrap prev edge ih => exact (sail_permissions edge.path wrapPerm h).trans (ih)
  | transform prev launch run path retire ih => exact (fft_permissions path h).trans (ih)
  | reverse prev turn path ih => exact (sail_permissions path.ran liftPolyPerm h).trans (ih)
  | encode prev sweep ih => exact (sweep_permissions sweep h).trans (ih)
  | finish prev exit ih => exact (sail_permissions exit.ran wrapPerm h).trans (ih)

open Crypto.Kzg.EvalToCoeff.RISCV64 in
theorem transform_permissions {base : Addr} {a : Call base} {env : Environment base a.cpu} {out : CPU}
    (run : Scheduled a env es out) (h : Holds env.schedule p) :
    out.mem.perm p = a.cpu.mem.perm p := by
  cases run with
  | phases first root second bit third launch run path stable last =>
    exact (sail_permissions last.ran wrapPerm h).trans
      ((fft_permissions path h).trans
       ((sail_permissions third.ran wrapPerm h).trans
        ((sail_permissions bit.ran liftPolyPerm h).trans
         ((sail_permissions second.ran wrapPerm h).trans
          ((sail_permissions root.ran (fun x => ⟨x,rfl,rfl⟩) h).trans
           (sail_permissions first.ran wrapPerm h))))))

#print axioms history_permissions
#print axioms transform_permissions
end Crypto.Kzg.ComputeCells.RISCV64
