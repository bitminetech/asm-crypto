import Proofs.Secp256k1ECDH.RISCVPeer

namespace Crypto.Secp256k1.ECDH.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)

theorem lift_run_public {base : BitVec 64} {s t : CPU}
    (left : LiftRequirements base s) (right : LiftRequirements base t)
    (cs : Initial base s) (ct : Initial base t)
    (stack : s.reg 2 = t.reg 2) (ptr : s.reg 10 = t.reg 10)
    (bytes : initialKey s = initialKey t)
    {p q} (first : LiftRun base s p) (second : LiftRun base t q) : p = q := by
  obtain ⟨u,tr,path,obs,r,rfl⟩ := first
  obtain ⟨v,ts,run,obs',r',rfl⟩ := second
  have x := load_started cs
  have y := load_started ct
  have entry : LiftX.RISCV64.SamePublic (loadStart s) (loadStart t) := by
    refine ⟨?_,?_,?_,(left.input_eq cs).trans (bytes.trans (right.input_eq ct).symm),x.link.trans y.link.symm⟩
    · rw [x.sp,y.sp,stack]
    · rw [x.lift_geometry.2.1,y.lift_geometry.2.1, ]; exact ptr
    · rw [x.lift_geometry.2.2,y.lift_geometry.2.2,projective_base,projective_base,stack]
  have ls := left.lift_child (start_replay cs) x (start_kept cs x).1
  have lt := right.lift_child (start_replay ct) y (start_kept ct y).1
  have h := LiftX.RISCV64.Observed.public_trace ls lt entry obs obs'
  have last := LiftX.RISCV64.leave_public ls lt entry path run r r'
  rw [h,last]

theorem lift_bound {base : BitVec 64} {s : CPU} {events}
    (run : LiftRun base s events) : events.length ≤ LiftX.RISCV64.stepBound := by
  obtain ⟨u,tr,path,obs,r,rfl⟩ := run
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (LiftX.RISCV64.blockTrace_length LiftX.RISCV64.leave u))

end Crypto.Secp256k1.ECDH.RISCV64
