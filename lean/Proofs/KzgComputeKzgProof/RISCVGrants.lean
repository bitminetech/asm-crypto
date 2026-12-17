import Proofs.BlsSkToPk.RISCVNativeFrame
import Proofs.KzgComputeCells.RISCVReadable
namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.BlsG1Affine.RISCV64 (SailPath InverseSchedule)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000


open Crypto.Kzg.ComputeCells.RISCV64 (Readable)
def GrantsAt (s t : CPU) (p : Addr) :=
  Readable t.mem s.mem p ∧ (s.mem.canWrite p 1 = true → t.mem.canWrite p 1 = true)
theorem GrantsAt.same {s t : CPU} {p : Addr} (h : t.mem.cells p = s.mem.cells p) : GrantsAt s t p :=
  ⟨Readable.same h,fun ok => by
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,h] using ok⟩

theorem GrantsAt.trans {s t u : CPU} {p : Addr} (b : GrantsAt t u p) (a : GrantsAt s t p) :
    GrantsAt s u p := ⟨b.1.trans a.1,b.2 ∘ a.2⟩

theorem Projection.grants {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (checked : Projection α project width apply observe) (op : α) (s : CPU) (p : Addr) :
    GrantsAt s (apply op s) p := by
  have keep (a : Access) (ok : a.permitted s.mem = true) : a.permitted (apply op s).mem = true := by
    cases checked with
    | aes => exact Crypto.AES128CTR.RISCV64.Op.permitted_after op s a ok
    | poly => exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core op) s a ok
    | scalar =>
      cases op with
      | core i => exact Crypto.AES128CTR.RISCV64.Op.permitted_after i s a ok
      | _ => exact ok
    | exponent =>
      cases op with
      | core i => exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core i) s a ok
      | shiftNibble => exact ok
      | branchSigned => simp only [Crypto.BlsFpPow.RISCV64.Op.step]; split <;> exact ok
  constructor
  · simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using keep (.read p .byte)
  · simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using keep (.write p .byte)

def Grants (P : Addr → Prop) (s : CPU) (_ : List (List Access)) (t : CPU) :=
  ∀ p, P p → GrantsAt s t p

variable {P Q : Addr → Prop} {env : MemorySchedule P} {incl : ∀ p, Q p → P p}
  {offset : Nat} {s t u : CPU} {m n : Machine} {e f : List (List Access)}


theorem Grants.append (a : Grants P s e t) (b : Grants P t f u) : Grants P s (e ++ f) u :=
  fun p hit => (b p hit).trans (a p hit)

theorem grants_op {α : Type} {project : _ → Option α} {width : α → Nat} {apply : α → CPU → CPU}
    {observe : α → CPU → List Access}
    (checked : Projection α project width apply observe)
    (path : OpSchedule project width apply observe (restrictSchedule env incl) offset m s e n t) :
    Grants P s e t :=
  by
    have same : OpSchedule project width apply observe env offset m s e n t := by
      induction path with
      | nil => exact .nil _ _ _
      | cons decoded projection step _ ih => exact .cons decoded projection step ih
    intro p hp
    clear path
    induction same with
    | nil => exact GrantsAt.same rfl
    | @cons tick m next final s out op ast events decoded projection step tail ih =>
      exact ih.trans ((checked.grants op (s.write (env.advance tick s)) p).trans
        (GrantsAt.same (env.preserves tick s p hp).symm))

theorem grants_power (path : Crypto.BlsFpPow.RISCV64.Standard.SailPath (restrictSchedule env incl)
    offset m s e n t) : Grants P s e t := by
  induction path with
  | done => exact fun _ _ => GrantsAt.same rfl
  | wrapper first _ ih => exact (grants_op .exponent first).append ih
  | product first _ ih => exact (grants_op .poly first).append ih

variable {inner : BorrowScope} {sub : ∀ p, inner.protected p → P p} {base : Addr}

theorem grants_inverse (path : InverseSchedule (authority := inner) (restrictSchedule env sub)
    base offset m s e n t) : Grants P s e t := by
  obtain ⟨front,mid,back,_,_,_,start,enter,_,rfl,a,_,rfl,b,c⟩ := path.retires
  have step : Grants P start (BlsFpInverse.RISCV64.Standard.callEvents base)
      (BlsFpInverse.RISCV64.Standard.linkStep
        (start.write ((restrictSchedule env sub).advance (offset+front.length) start))) := by
    intro p hit
    apply GrantsAt.same
    exact (env.preserves (offset+front.length) start p hit).symm
  exact (grants_op .poly a).append (step.append ((grants_power b).append (grants_op .poly c)))

theorem grants_affine (path : SailPath (authority := inner) (restrictSchedule env sub)
    base offset m s e n t) : Grants P s e t := by
  induction path with
  | nil => exact fun _ _ => GrantsAt.same rfl
  | segment x => exact grants_op .aes x
  | inverse x => exact grants_inverse x
  | multiply x => exact grants_op .poly x
  | append _ _ a b => exact a.append b

open Crypto.BlsG1Compress.RISCV64 (Caller AmbientSailExecution)
theorem grants_compress {c : Caller base} {ctx : c.Environment}
    (inclusion : ∀ p, (BlsG1Compress.RISCV64.scope base c.cpu).protected p → P p)
    (eq : ctx.schedule = restrictSchedule env inclusion)
    (path : AmbientSailExecution ctx e t) : Grants P c.cpu e t := by
  obtain ⟨parts,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c₁,d,f,g,h,_,_,rfl⟩ := path
  rw [eq] at a b c₁ d f g h
  have left := (grants_op .aes a).append (grants_affine b)
  have mid := (left.append (grants_op .aes c₁)).append (grants_op .poly d)
  exact ((mid.append (grants_op .aes f)).append (grants_op .poly g)).append (grants_op .aes h)

end Crypto.BlsSkToPk.RISCV64
