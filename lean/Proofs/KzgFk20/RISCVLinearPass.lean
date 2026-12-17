import Proofs.KzgFk20.RISCVLinearEntry
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

structure LinearPass (w : Session) (b : Bool) (u t : CPU) (fs : Events) (e : Nat) : Prop where
  path : Crypto.RISCV64.Linked.Replay (G1Lincomb.RISCV64.images u) u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) (w.req.combination e).writable
  result : (w.req.combination e).Result (view u) (view t) (t.reg 10#5)

theorem IntoLinear.linear_pass (a : w.IntoLinear b s u es e) (room : 1616 ≤ w.frame.child)
    (run : G1Lincomb.RISCV64.LocalPath (linearCtx w b u e) (linearCtx w b u e).entry fs v)
    (res : G1Lincomb.RISCV64.Result (linearCtx w b u e) v) :
    ∃ t, w.LinearPass b u t fs e := by
  have eq : (linearCtx w b u e).req = w.req.combination e := a.request
  have answer := res.output
  rw [eq] at answer
  have walk := G1Lincomb.RISCV64.Walk.linked (base := u) run
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsG1Mul.Standard.RISCV64.restore_replay
    (scope := linearScope w.req w.frame e) walk u rfl
  subst v
  have stable : ReturnFrame w.req w.frame (view u) (view t) (w.req.combination e).writable :=
    ⟨fun p hp no => frame p (fun x => x.elim hp no)⟩
  have ret : ChildReturn u t := ⟨res.pc,res.stack,res.saved 2,res.saved 3,res.saved 4,res.saved 5,res.saved 6,res.saved 7,res.saved 8⟩
  exact ⟨t,path,ret,stable,linear_result (linearScope w.req w.frame e) answer⟩

theorem linear_pair (a : w.IntoLinear b s u es e) (g : w.IntoLinear b' t v es e) (room : 1616 ≤ w.frame.child)
    (l : G1Lincomb.RISCV64.Admission rom (linearCtx w b u e)) (r : G1Lincomb.RISCV64.Admission rom (linearCtx w b' v e))
    (xs : (w.req.combination e).xs (view u) = (w.req.combination e).xs (view v)) :
    ∃ x y fs, w.LinearPass b u x fs e ∧ w.LinearPass b' v y fs e ∧
      fs.length ≤ G1Lincomb.RISCV64.instructionBound (width e) := by
  have p : (linearCtx w b u e).req = w.req.combination e := a.request
  have q : (linearCtx w b' v e).req = w.req.combination e := g.request
  have pub : G1Lincomb.RISCV64.Public (linearCtx w b u e) (linearCtx w b' v e) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [p,q]
    · change G1Lincomb.RISCV64.layoutAt u = G1Lincomb.RISCV64.layoutAt v
      rw [G1Lincomb.RISCV64.layoutAt,G1Lincomb.RISCV64.layoutAt,a.stack,g.stack]
    · change u.pc = v.pc
      rw [a.pc,g.pc]
    · rw [p]
      change (w.req.combination e).xs (restrictMem (linearScope w.req w.frame e) (view u)) =
        (w.req.combination e).xs (restrictMem (linearScope w.req w.frame e) (view v))
      rw [linear_scalars,linear_scalars,xs]
  obtain ⟨_,_,ts,f,h,n,x,y⟩ := G1Lincomb.RISCV64.local_pair pub l r
  obtain ⟨_,j⟩ := a.linear_pass room f x
  obtain ⟨_,k⟩ := g.linear_pass room h y
  exact ⟨_,_,ts,j,k,n⟩

theorem LinearPass.advance (p : w.LinearPass b u t fs e) (he : e < 63)
    (input : w.req.Inputs st m) (building : Building w.req st m (view u) e) :
    t.reg 10#5 = 0 ∧ Building w.req st m (view t) (e+1) ∧
    Preserved w.req w.frame (view u) (view t) :=
  building.advance w.layout he input p.frame p.result

#print axioms linear_pair
#print axioms LinearPass.advance

end Session

end Crypto.Kzg.Fk20.RISCV64
