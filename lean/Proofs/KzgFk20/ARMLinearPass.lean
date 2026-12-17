import Proofs.BlsG1Compress.ARMPlatform
import Proofs.KzgFk20.ARMLinearEntry
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

structure LinearPass (w : Session) (b : Bool) (u t : State) (fs : Events) (e : Nat) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (G1Lincomb.ARM64.programs u.pc) u fs t
  platform : Crypto.BlsG1Compress.ARM64.Platform u t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) (w.req.combination e).writable
  result : (w.req.combination e).Result (view u) (view t) (t.readReg64 .x0)

theorem IntoLinear.linear_pass (a : w.IntoLinear b s u es e) (room : 1520 ≤ w.frame.child)
    (run : G1Lincomb.ARM64.LocalPath (linearCtx w b u e) (linearCtx w b u e).entry fs v)
    (res : G1Lincomb.ARM64.Result (linearCtx w b u e) v) :
    ∃ t, w.LinearPass b u t fs e := by
  have eq : (linearCtx w b u e).req = w.req.combination e := a.request
  have answer := res.output
  rw [eq] at answer
  have walk : Crypto.ARM64.Linked.LinkedExecution (G1Lincomb.ARM64.programs u.pc) (linearCtx w b u e).entry fs v := run.1
  obtain ⟨t,path,seen,frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path
    (scope := linearScope w.req w.frame e) walk u rfl
  subst v
  have stable : ReturnFrame w.req w.frame (view u) (view t) (w.req.combination e).writable :=
    ⟨fun p hp no => frame p (fun x => x.elim hp no)⟩
  have ret : ChildReturn u t := ⟨res.pc,res.stack,res.live,res.saved 2,res.saved 3,res.saved 4,res.saved 5,res.saved 6,res.saved 7,res.saved 8⟩
  exact ⟨t,path,Crypto.BlsG1Compress.ARM64.platform_of_view (linearScope w.req w.frame e) run.2,ret,stable,linear_result (linearScope w.req w.frame e) answer⟩

theorem linear_pair (a : w.IntoLinear b s u es e) (g : w.IntoLinear b' t v es e) (room : 1520 ≤ w.frame.child)
    (l : G1Lincomb.ARM64.Admission rom (linearCtx w b u e)) (r : G1Lincomb.ARM64.Admission rom (linearCtx w b' v e))
    (xs : (w.req.combination e).xs (view u) = (w.req.combination e).xs (view v)) :
    ∃ x y fs, w.LinearPass b u x fs e ∧ w.LinearPass b' v y fs e ∧
      fs.length ≤ G1Lincomb.ARM64.instructionBound (width e) := by
  have p : (linearCtx w b u e).req = w.req.combination e := a.request
  have q : (linearCtx w b' v e).req = w.req.combination e := g.request
  have pub : G1Lincomb.ARM64.Public (linearCtx w b u e) (linearCtx w b' v e) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [p,q]
    · change G1Lincomb.ARM64.layoutAt u = G1Lincomb.ARM64.layoutAt v
      rw [G1Lincomb.ARM64.layoutAt,G1Lincomb.ARM64.layoutAt,a.stack,g.stack]
    · change u.pc = v.pc
      rw [a.pc,g.pc]
    · rw [p]
      change (w.req.combination e).xs (restrictMem (linearScope w.req w.frame e) (view u)) =
        (w.req.combination e).xs (restrictMem (linearScope w.req w.frame e) (view v))
      rw [linear_scalars,linear_scalars,xs]
  obtain ⟨_,_,ts,f,h,n,x,y⟩ := G1Lincomb.ARM64.local_pair pub l r (a.ret.trans g.ret.symm)
  obtain ⟨_,j⟩ := a.linear_pass room f x
  obtain ⟨_,k⟩ := g.linear_pass room h y
  exact ⟨_,_,ts,j,k,n⟩

theorem LinearPass.advance (p : w.LinearPass b u t fs e) (he : e < 63)
    (input : w.req.Inputs st m) (building : Building w.req st m (view u) e) :
    t.readReg64 .x0 = 0 ∧ Building w.req st m (view t) (e+1) ∧
    Preserved w.req w.frame (view u) (view t) :=
  building.advance w.layout he input p.frame p.result

#print axioms linear_pair
#print axioms LinearPass.advance

end Session

end Crypto.Kzg.Fk20.ARM64
