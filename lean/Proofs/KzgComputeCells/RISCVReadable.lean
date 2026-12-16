import Proofs.KzgComputeCells.RISCVPermissions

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


def Readable (after before : Arm64.Memory) (p : BitVec 64) :=
  before.canRead p 1 = true → after.canRead p 1 = true

theorem Readable.trans {x y z : Arm64.Memory} (b : Readable z y p) (a : Readable y x p) :
    Readable z x p := fun ok => b (a ok)

theorem Readable.same {x y : Arm64.Memory} (eq : x.cells p = y.cells p) : Readable x y p := by
  have e := Crypto.ARM64.Imported.canRead_cells_eq x y p 1 (by
    intro i hi
    have z : i = 0 := by omega
    simpa [z] using eq)
  exact fun ok => e.trans ok

private theorem read_after (op : Op) (u : CPU) (p : Addr) :
    Readable (op.step u).mem u.mem p := by
  intro ok
  let a := Access.read p .byte
  have h : a.permitted u.mem = true := by
    simpa [a,Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using ok
  have preserved : a.permitted (op.step u).mem = true := by
    cases op with
    | shiftLeft => exact h
    | core inner =>
      cases inner
      · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ u a h
      · exact h
  simpa [a,Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using preserved

theorem sail_readable {α : Type} {project : Nat × LeanRV64D.instruction → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU} {m n : Machine}
    (path : OpSchedule project width apply observe env tick m s es n out)
    (lift : ∀ a, ∃ op : Op, apply a = op.step ∧ observe a = op.accesses)
    (h : Holds env p) : Readable out.mem s.mem p := by
  induction path with
  | nil => exact fun ok => ok
  | @cons tick _ _ _ before _ a _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    obtain ⟨op,step,_⟩ := lift a
    have same : Readable (apply a actual).mem before.mem p := by
      rw [step]
      exact (read_after op actual p).trans (Readable.same (h tick before))
    exact ih.trans same

theorem fft_readable {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {m n : Machine}
    (path : Fft.RISCV64.SailRun base env tick m s es n out)
    (h : Holds env p) : Readable out.mem s.mem p := by
  induction path with
  | nil => exact fun ok => ok
  | @cons tick _ _ _ before _ op _ _ _ _ _ _ _ _ ih =>
    let actual := before.write (env.advance tick before)
    exact ih.trans ((read_after op actual p).trans (Readable.same (h tick before)))

private theorem wrapPerm (x : Crypto.X25519.Invert.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core x,rfl,rfl⟩

private theorem liftPolyPerm (x : Crypto.Poly1305.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core (.core (.core x)),rfl,rfl⟩

open Crypto.Kzg.EvalToCoeff.RISCV64 in
theorem transform_readable {base : Addr} {a : Call base} {env : Environment base a.cpu} {out : CPU}
    (run : Scheduled a env es out) (h : Holds env.schedule p) :
    Readable out.mem a.cpu.mem p := by
  cases run with
  | phases first root second bit third launch run path stable last =>
    exact (sail_readable last.ran wrapPerm h).trans
      ((fft_readable path h).trans
       ((sail_readable third.ran wrapPerm h).trans
        ((sail_readable bit.ran liftPolyPerm h).trans
         ((sail_readable second.ran wrapPerm h).trans
          ((sail_readable root.ran (fun x => ⟨x,rfl,rfl⟩) h).trans
           (sail_readable first.ran wrapPerm h))))))

#print axioms transform_readable
end Crypto.Kzg.ComputeCells.RISCV64
