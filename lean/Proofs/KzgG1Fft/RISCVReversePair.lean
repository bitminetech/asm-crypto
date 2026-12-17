import Proofs.KzgFft.RISCVReversalPair
import Proofs.KzgG1Fft.RISCVTransform

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
variable {c : Context} {s t : CPU} {es : Events}


abbrev ReversePath (c : Context) (s : CPU) :=
  Crypto.Poly1305.RISCV64.Replay Crypto.KzgBitReversal.riscvInstructions (revAt c) s
    (Crypto.KzgBitReversal.RISCV64.callCode c.req.k 144)

theorem Ready.extended {op : Crypto.X25519.Invert.RISCV64.Op} (h : Ready c s)
    (g : (op.accesses s).all (Access.permitted s.mem) = true) : Ready c (op.step s) := by
  have perm := op.permissions s
  refine ⟨h.layout,h.code.after_step (op := op) g,
    ⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  cases op with
  | core i =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,Crypto.X25519.Invert.RISCV64.Op.step] using
      i.permitted_after s (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read p hp)
  | shiftRight => exact h.read p hp

theorem preservePoly {bytes base ops}
    (h : Ready c s) (path : Crypto.Poly1305.RISCV64.Replay bytes base s ops es t) :
    Ready c t ∧ ∀ p, (view t).perm p = (view s).perm p := by
  induction path with
  | nil => exact ⟨h,fun _ => rfl⟩
  | @step s t op ops events _ g _ ih =>
    obtain ⟨r,perm⟩ := ih (h.extended (op := .core (.core op)) g)
    exact ⟨r,fun p => (perm p).trans (op.permissions s p)⟩
def reversalCost (k : Nat) := 2 + Crypto.KzgBitReversal.RISCV64.stepBound k 144

theorem reverse_pair {d : Context} (same : Public c d)
    (a : Dispatched c s) (b : Dispatched d t) (r : ReversalImage c) (q : ReversalImage d) :
    ∃ u v events, ReversePath c s events u ∧ ReversePath d t events v ∧
      events.length ≤ reversalCost c.req.k ∧ StageEntry c u ∧ StageEntry d v := by
  have addr : revAt c = revAt d := by rw [revAt,revAt,same.base]
  have state : s.reg 10#5 = t.reg 10#5 := by rw [a.state,b.state,same.req]
  have count : s.reg 11#5 = t.reg 11#5 := by rw [a.count,b.count,same.req]
  have stride : s.reg 12#5 = t.reg 12#5 := by rw [a.stride,b.stride,strideAt,strideAt,same.base]
  have bits : c.req.k = d.req.k := congrArg Request.k same.req
  have ret : s.reg 1#5 = t.reg 1#5 := by rw [a.ret,b.ret,same.base]
  obtain ⟨u,v,es,x,y,le,lft,rgt⟩ := Crypto.KzgBitReversal.RISCV64.paired_at
    (a.invocation r) (b.invocation q) addr ⟨ret,state,bits,rfl,count,stride⟩
  have right : ReversePath d t es v := y
  obtain ⟨p,uPerm⟩ := preservePoly a.ready x
  obtain ⟨q',vPerm⟩ := preservePoly b.ready right
  exact ⟨u,v,es,x,right,le,a.resume r p uPerm lft,b.resume q q' vPerm rgt⟩

#print axioms reverse_pair

end Crypto.Kzg.G1Fft.RISCV64
