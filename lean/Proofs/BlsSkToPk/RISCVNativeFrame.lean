import Proofs.BlsSkToPk.BlsNative

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.BlsG1Affine.RISCV64 (SailPath InverseSchedule)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def Held (P : Addr → Prop) (s : CPU) (e : List (List Access)) (t : CPU) :=
  ∀ p, P p → (∀ i ∈ e, NoWrite i p) → t.mem.cells p = s.mem.cells p

variable {P Q : Addr → Prop} {env : MemorySchedule P} {incl : ∀ p, Q p → P p}
  {offset : Nat} {s t u : CPU} {m n : Machine} {e f : List (List Access)}

theorem Held.append (a : Held P s e t) (b : Held P t f u) : Held P s (e ++ f) u :=
  fun p hit outside => (b p hit (fun i h => outside i (List.mem_append_right _ h))).trans
    (a p hit (fun i h => outside i (List.mem_append_left _ h)))

theorem held_op {α : Type} {project : _ → Option α} {width : α → Nat} {apply : α → CPU → CPU}
    {observe : α → CPU → List Access}
    (checked : Projection α project width apply observe)
    (path : OpSchedule project width apply observe (restrictSchedule env incl) offset m s e n t) :
    Held P s e t :=
  by
    have same : OpSchedule project width apply observe env offset m s e n t := by
      induction path with
      | nil => exact .nil _ _ _
      | cons decoded projection step _ ih => exact .cons decoded projection step ih
    exact segment_frame checked same

theorem held_power (path : Crypto.BlsFpPow.RISCV64.Standard.SailPath (restrictSchedule env incl)
    offset m s e n t) : Held P s e t := by
  induction path with
  | done => exact fun _ _ _ => rfl
  | wrapper first _ ih => exact (held_op .exponent first).append ih
  | product first _ ih => exact (held_op .poly first).append ih

variable {inner : BorrowScope} {sub : ∀ p, inner.protected p → P p} {base : Addr}

theorem held_inverse (path : InverseSchedule (authority := inner) (restrictSchedule env sub)
    base offset m s e n t) : Held P s e t := by
  obtain ⟨front,mid,back,_,_,_,start,enter,_,rfl,a,_,rfl,b,c⟩ := path.retires
  have step : Held P start (BlsFpInverse.RISCV64.Standard.callEvents base)
      (BlsFpInverse.RISCV64.Standard.linkStep
        (start.write ((restrictSchedule env sub).advance (offset+front.length) start))) := by
    intro p hit _
    exact (env.preserves (offset+front.length) start p hit).symm
  exact (held_op .poly a).append (step.append ((held_power b).append (held_op .poly c)))

theorem held_affine (path : SailPath (authority := inner) (restrictSchedule env sub)
    base offset m s e n t) : Held P s e t := by
  induction path with
  | nil => exact fun _ _ _ => rfl
  | segment x => exact held_op .aes x
  | inverse x => exact held_inverse x
  | multiply x => exact held_op .poly x
  | append _ _ a b => exact a.append b

open Crypto.BlsG1Compress.RISCV64 (Caller AmbientSailExecution)
theorem held_compress {c : Caller base} {ctx : c.Environment}
    (inclusion : ∀ p, (BlsG1Compress.RISCV64.scope base c.cpu).protected p → P p)
    (eq : ctx.schedule = restrictSchedule env inclusion)
    (path : AmbientSailExecution ctx e t) : Held P c.cpu e t := by
  obtain ⟨parts,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c₁,d,f,g,h,_,_,rfl⟩ := path
  rw [eq] at a b c₁ d f g h
  have left := (held_op .aes a).append (held_affine b)
  have mid := (left.append (held_op .aes c₁)).append (held_op .poly d)
  exact ((mid.append (held_op .aes f)).append (held_op .poly g)).append (held_op .aes h)

end Crypto.BlsSkToPk.RISCV64
