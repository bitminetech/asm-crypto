import Proofs.BlsClearCofactor.RISCVPhysical

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)


open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFpInverse.RISCV64.Standard (linkStep linkInstruction callEvents)
variable {scope : BorrowScope} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}
variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

/-- A flat projection of Physical. Each observation has one successful Sail
retirement, including the inverse routine's indirect call. The original
Physical witness retains each segment's decoder and linked program. -/
inductive Retirement {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → Trace → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : Retirement env tick m s [] m s
  | cons {tick : Nat} {m n final : Machine} {s mid out : CPU} {row : List Access}
      {ast : LeanRV64D.instruction} {events : Trace}
      (step : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) n)
      (localRun : (∃ (α : Type), ∃ proj width apply observe,
          @OpSchedule α proj width apply observe P env tick m s [row] n mid) ∨
        (ast = linkInstruction ∧ mid = linkStep (s.write (env.advance tick s)) ∧
          ∃ base, [row] = callEvents base))
      (tail : Retirement env (tick+1) n mid events final out) :
      Retirement env tick m s (row :: events) final out

theorem Retirement.append (l : Retirement env tick m s e m' t)
    (r : Retirement env (tick+e.length) m' t f last u) :
    Retirement env tick m s (e ++ f) last u := by
  induction l with
  | nil => exact r
  | cons step localRun _ ih =>
    refine .cons step localRun (ih ?_)
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using r

theorem Retirement.adapt {Q : Addr → Prop} {other : MemorySchedule Q}
    (x : Retirement env tick m s e m' t) (same : env.advance = other.advance) :
    Retirement other tick m s e m' t := by
  induction x with
  | nil => exact .nil ..
  | cons step localRun _ ih =>
    rw [same] at step
    refine .cons step ?_ ih
    rcases localRun with ⟨α,proj,width,apply,observe,h⟩ | h
    · left
      refine ⟨α,proj,width,apply,observe,?_⟩
      have convert {tick : Nat} {m m' : Machine} {s t : CPU} {e : Trace}
          (x : OpSchedule proj width apply observe env tick m s e m' t) :
          OpSchedule proj width apply observe other tick m s e m' t := by
        induction x with
        | nil => exact .nil ..
        | cons decoded projEq step _ ih =>
          rw [same] at decoded step ih ⊢
          exact .cons decoded projEq step ih
      exact convert h
    · right;rw [same] at h;exact h

theorem retire_ops {α : Type} {proj : Nat × LeanRV64D.instruction → Option α}
    {width : α → Nat} {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (run : OpSchedule proj width apply observe env tick m s e m' t) :
    Retirement env tick m s e m' t := by
  induction run with
  | nil => exact .nil ..
  | cons decoded projection step _ ih =>
    exact .cons step (.inl ⟨α,proj,width,apply,observe,.cons decoded projection step (.nil ..)⟩) ih

theorem retire_power (run : BlsFpPow.RISCV64.Standard.SailPath env tick m s e m' t) :
    Retirement env tick m s e m' t := by
  induction run with
  | done => exact .nil ..
  | wrapper a _ ih | product a _ ih => exact (retire_ops a).append ih

variable {sc : BorrowScope} {sched : MemorySchedule sc.protected}

theorem retire_inverse (run : BlsFpInverse.RISCV64.Standard.EnclosingSail sched base tick m s e m' t) :
    Retirement sched tick m s e m' t := by
  obtain ⟨front,middle,back,_,_,_,before,entered,after,rfl,a,link,rfl,b,d⟩ := run
  refine (retire_ops a).append ?_
  exact .cons link (.inr ⟨rfl,rfl,_,rfl⟩) ((retire_power b).append (retire_ops d))

theorem retire_fp2 (run : BlsFp2Inverse.RISCV64.SailPath sched base tick m s e m' t) :
    Retirement sched tick m s e m' t := by
  induction run with
  | empty => exact .nil ..
  | segment h => exact retire_ops h
  | inverse h => exact retire_inverse h
  | append _ _ a b => exact a.append b

theorem retire_affine (run : BlsG2Affine.RISCV64.SailPath sched base tick m s e m' t) :
    Retirement sched tick m s e m' t := by
  induction run with
  | nil => exact .nil ..
  | segment h => exact retire_ops h
  | inverse h => exact retire_fp2 h
  | append _ _ a b => exact a.append b

theorem retire_mul (run : BlsPsi.RISCV64.MultiplySailPath env tick m s e m' t) :
    Retirement env tick m s e m' t := by
  induction run with
  | nil => exact .nil ..
  | segment h _ ih => exact (retire_ops h).append ih

theorem retire_psi (run : BlsPsi.RISCV64.SailPath sched base tick m s e m' t) :
    Retirement sched tick m s e m' t := by
  induction run with
  | wrapper a | negate a => exact retire_ops a
  | affine a => exact retire_affine a
  | multiply a => exact retire_mul a
  | append _ _ front back => exact front.append back

theorem Physical.retirement (run : Physical entry ctx tick m s a e last t b) :
    Retirement ctx.schedule tick m a e last b := by
  induction run with
  | arithmetic _ _ h => exact retire_ops h
  | psi _ _ h => exact (retire_psi h).adapt rfl
  | psi2 _ _ h => exact (retire_affine h).adapt rfl
  | append _ _ x y => exact x.append y

#print axioms Physical.retirement

end Crypto.BlsClearCofactor.RISCV64
