import Proofs.KzgComputeCells.RISCVSemantic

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

def Holds {P : Addr → Prop} (env : MemorySchedule P) (p : Addr) :=
  ∀ t s, (env.advance t s).cells p = s.mem.cells p

def Unwritten (p : Addr) (events : List (List Access)) :=
  ∀ e ∈ events, ∀ a ∈ e, ¬(memoryEvent a).writes p

variable {p : Addr} {es f : List (List Access)}
theorem Unwritten.left (h : Unwritten p (es ++ f)) : Unwritten p es :=
  fun e hit => h e (List.mem_append_left _ hit)
theorem Unwritten.right (h : Unwritten p (es ++ f)) : Unwritten p f :=
  fun e hit => h e (List.mem_append_right _ hit)

theorem sail_keeps {α : Type} {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU} {m n : Machine}
    (path : OpSchedule project width apply observe env tick m s es n out)
    (lift : ∀ a, ∃ op : Op, apply a = op.step ∧ observe a = op.accesses)
    (h : Holds env p) (off : Unwritten p es) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons tick _ _ _ before _ a _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    have clean : ∀ x ∈ observe a actual, ¬(memoryEvent x).writes p := off _ List.mem_cons_self
    have same : (apply a actual).mem.cells p = before.mem.cells p := by
      obtain ⟨op,step,log⟩ := lift a
      rw [log] at clean
      rw [step]
      let scope : BorrowScope := ⟨fun _ => True, fun q => q ≠ p⟩
      have rights : ∀ x ∈ op.accesses actual, CallAccess scope (memoryEvent x) := by
        intro x hx
        refine ⟨fun _ _ => .inl trivial,fun q hit eq => clean x hx (eq ▸ hit),?_,?_⟩ <;>
          cases x <;> exact fun _ impossible => impossible
      exact (op_frame scope actual op rights p (fun f => f rfl)).trans (h tick before)
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans same


theorem fft_keeps {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {m n : Machine}
    (path : Fft.RISCV64.SailRun base env tick m s es n out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons tick _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    let scope : BorrowScope := ⟨fun _ => True, fun q => q ≠ p⟩
    have rights : ∀ x ∈ op.accesses actual, CallAccess scope (memoryEvent x) := by
      intro x hx
      refine ⟨fun _ _ => .inl trivial,fun q hit eq => off _ List.mem_cons_self x hx (eq ▸ hit),?_,?_⟩ <;>
        cases x <;> exact fun _ impossible => impossible
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans
      ((op_frame scope actual op rights p (fun f => f rfl)).trans (h tick before))

private theorem wrap (x : Crypto.X25519.Invert.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core x,rfl,rfl⟩

private theorem liftPoly (x : Crypto.Poly1305.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core (.core (.core x)),rfl,rfl⟩

open Crypto.Kzg.ExtendedCells.RISCV64 in
theorem sweep_keeps {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {i tick : Nat} {m n : Machine} (run : Sweep c env i tick m u es n out)
    (h : Holds env.schedule p) (off : Unwritten p es) : out.mem.cells p = u.mem.cells p := by
  induction run with
  | nil => rfl
  | more _ head call child bump later ih =>
    exact (ih off.right).trans ((sail_keeps bump.path wrap h off.left.right).trans
      ((sail_keeps child.path liftPoly h off.left.left.right).trans (sail_keeps head.path wrap h off.left.left.left)))

open Crypto.Kzg.ExtendedCells.RISCV64 in
theorem history_keeps {base : Addr} {a : Call base} {env : Environment base a.cpu} {out : CPU} {n : Machine}
    (run : History a env es n out) (h : Holds env.schedule p) (off : Unwritten p es) :
    out.mem.cells p = a.cpu.mem.cells p := by
  induction run with
  | start first root =>
    exact (sail_keeps root.ran (fun x => ⟨x,rfl,rfl⟩) h off.right).trans (sail_keeps first.ran wrap h off.left)
  | wrap prev edge ih => exact (sail_keeps edge.path wrap h off.right).trans (ih off.left)
  | transform prev launch run path retire ih => exact (fft_keeps path h off.right).trans (ih off.left)
  | reverse prev turn path ih => exact (sail_keeps path.ran liftPoly h off.right).trans (ih off.left)
  | encode prev sweep ih => exact (sweep_keeps sweep h off.right).trans (ih off.left)
  | finish prev exit ih => exact (sail_keeps exit.ran wrap h off.right).trans (ih off.left)

open Crypto.Kzg.EvalToCoeff.RISCV64 in
theorem transform_keeps {base : Addr} {a : Call base} {env : Environment base a.cpu} {out : CPU}
    (run : Scheduled a env es out) (h : Holds env.schedule p) (off : Unwritten p es) :
    out.mem.cells p = a.cpu.mem.cells p := by
  cases run with
  | phases first root second bit third launch run path stable last =>
    exact (sail_keeps last.ran wrap h off.right).trans
      ((fft_keeps path h off.left.right).trans
       ((sail_keeps third.ran wrap h off.left.left.right).trans
        ((sail_keeps bit.ran liftPoly h off.left.left.left.right).trans
         ((sail_keeps second.ran wrap h off.left.left.left.left.right).trans
          ((sail_keeps root.ran (fun x => ⟨x,rfl,rfl⟩) h off.left.left.left.left.left.right).trans
           (sail_keeps first.ran wrap h off.left.left.left.left.left.left))))))

#print axioms history_keeps
#print axioms transform_keeps
end Crypto.Kzg.ComputeCells.RISCV64
