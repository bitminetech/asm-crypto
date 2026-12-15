import Proofs.Secp256k1ECDH.X86Peer

namespace Crypto.Secp256k1.ECDH.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)

theorem lift_run_public {base : BitVec 64} {a b : Authority} {s t : Cpu}
    (left : LiftRequirements base a s) (right : LiftRequirements base b t)
    (cs : Initial base a s) (ct : Initial base b t)
    (ps : Placement base a s) (pt : Placement base b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ptr : s.regs.get .rdi = t.regs.get .rdi)
    (bytes : initialKey s = initialKey t)
    {p q} (first : LiftRun base a s p) (second : LiftRun base b t q) : p = q := by
  obtain ⟨u,tr,path,obs,r,rfl⟩ := first
  obtain ⟨v,ts,run,obs',r',rfl⟩ := second
  have x := load_started cs ps
  have y := load_started ct pt
  have entry : LiftX.X86_64.SamePublic (loadStart s) (loadStart t) := by
    refine ⟨?_,?_,?_,(left.input_eq cs ps).trans (bytes.trans (right.input_eq ct pt).symm),x.link.trans y.link.symm⟩
    · rw [x.stack,y.stack,stack]
    · rw [x.lift_geometry.2.1,y.lift_geometry.2.1, ]; exact ptr
    · rw [x.lift_geometry.2.2.1,y.lift_geometry.2.2.1,projective_base,projective_base,stack]
  have ls := left.lift_child (start_replay cs) x (start_kept cs x).1
  have lt := right.lift_child (start_replay ct) y (start_kept ct y).1
  have h := LiftX.X86_64.Observed.public_trace ls lt entry obs obs'
  have last := LiftX.X86_64.leave_public ls lt entry path run r r'
  rw [h,last]

theorem lift_bound {base : BitVec 64} {a : Authority} {s : Cpu} {events}
    (run : LiftRun base a s events) : events.length ≤ LiftX.X86_64.stepBound := by
  obtain ⟨u,tr,path,obs,r,rfl⟩ := run
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (LiftX.X86_64.parent_trace_length LiftX.X86_64.leave u))

end Crypto.Secp256k1.ECDH.X86_64
