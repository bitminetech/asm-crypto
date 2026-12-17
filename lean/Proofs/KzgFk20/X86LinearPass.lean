import Proofs.KzgEvaluate.X86Overlay
import Proofs.KzgFk20.X86LinearEntry
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

structure LinearPass (w : Session) (b : Bool) (u t : Cpu) (fs : Events) (e : Nat) : Prop where
  path : G1Lincomb.X86_64.LocalPath (linearCtx w b u e) u fs t
  ret : ChildReturn u t
  frame : ReturnFrame w.req w.frame (view u) (view t) (w.req.combination e).writable
  result : (w.req.combination e).Result (view u) (view t) (t.regs.get .rax)

theorem IntoLinear.linear_pass (a : w.IntoLinear b s u es e) (room : 1488 ≤ w.frame.child)
    (run : G1Lincomb.X86_64.LocalPath (linearCtx w b u e) (linearCtx w b u e).entry fs v)
    (res : G1Lincomb.X86_64.Result (linearCtx w b u e) v) :
    ∃ t, w.LinearPass b u t fs e := by
  have eq : (linearCtx w b u e).req = w.req.combination e := a.request
  have answer := res.output
  rw [eq] at answer

  have stable : ReturnFrame w.req w.frame (view u) (view v) (w.req.combination e).writable := by
    refine ⟨fun p hp no => Evaluate.X86_64.same_cells (run.keeps_unwritable p ?_)⟩
    intro hit
    exact hit.2.elim (fun x => hp ((a.child room).area.inside p x)) no
  have ret : ChildReturn u v := ⟨res.pc,res.stack,res.live,res.saved 0,res.saved 1,res.saved 2,res.saved 3,res.saved 4,res.saved 5⟩
  exact ⟨v,run,ret,stable,answer⟩

theorem linear_pair (a : w.IntoLinear b s u es e) (g : w.IntoLinear b' t v es e) (room : 1488 ≤ w.frame.child)
    (l : G1Lincomb.X86_64.Admission rom (linearCtx w b u e)) (r : G1Lincomb.X86_64.Admission rom (linearCtx w b' v e))
    (xs : (w.req.combination e).xs (view u) = (w.req.combination e).xs (view v)) :
    ∃ x y fs, w.LinearPass b u x fs e ∧ w.LinearPass b' v y fs e ∧
      fs.length ≤ G1Lincomb.X86_64.instructionBound (width e) := by
  have p : (linearCtx w b u e).req = w.req.combination e := a.request
  have q : (linearCtx w b' v e).req = w.req.combination e := g.request
  have pub : G1Lincomb.X86_64.Public (linearCtx w b u e) (linearCtx w b' v e) := by
    refine ⟨?_,?_,?_,rfl,?_⟩
    · rw [p,q]
    · change G1Lincomb.X86_64.layoutAt u = G1Lincomb.X86_64.layoutAt v
      rw [G1Lincomb.X86_64.layoutAt,G1Lincomb.X86_64.layoutAt,a.stack,g.stack]
    · change u.rip = v.rip
      rw [a.pc,g.pc]
    · rw [p]
      exact xs
  obtain ⟨_,_,ts,f,h,n,x,y⟩ := G1Lincomb.X86_64.local_pair pub l r
  obtain ⟨_,j⟩ := a.linear_pass room f x
  obtain ⟨_,k⟩ := g.linear_pass room h y
  exact ⟨_,_,ts,j,k,n⟩

theorem LinearPass.advance (p : w.LinearPass b u t fs e) (he : e < 63)
    (input : w.req.Inputs st m) (building : Building w.req st m (view u) e) :
    t.regs.get .rax = 0 ∧ Building w.req st m (view t) (e+1) ∧
    Preserved w.req w.frame (view u) (view t) :=
  building.advance w.layout he input p.frame p.result

#print axioms linear_pair
#print axioms LinearPass.advance

end Session

end Crypto.Kzg.Fk20.X86_64
