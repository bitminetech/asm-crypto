import Proofs.KzgProofImpl.RISCVFill

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Kzg.Evaluate.RISCV64 (masked BatchRun isolated_pair)
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (List Access)} {z y' : Fr} {ps qs ws : List Fr} {m : Arm64.Memory}

theorem Launch.batch (h : Launch c .batch s u)
    (p : s.pc = c.base + BitVec.ofNat 64 (startPC .batch)) : AtBatch c u := by
  have r := h.start.regs
  refine ⟨h.active.ready,h.pc,h.stack,?_⟩
  unfold BatchInverse.RISCV64.args
  rw [h.left,h.right,h.dest,first,second,third,r.work,p,BitVec.add_assoc]
  rfl

theorem Launch.keep_factors (h : Launch c .batch s u)
    (f : Filled c.req z y m (view s) 0 ps ws) (len : ws.length = 4096) (sz : ps.length = 4096) :
    Filled c.req z y m (view u) 0 ps ws := by
  have l := h.active.ready.layout
  have stable : Still c.req (view s) (view u) :=
    fun p hit => h.store p (mt (l.child p) (l.apart p hit))
  refine ⟨f.keep.trans stable.stable,f.roots.trans (stable.hold l.valid.roots_inside),
    fun j hj => False.elim (Nat.not_lt_zero j hj),fun j hj => False.elim (Nat.not_lt_zero j hj),?_,?_⟩
  · have keep := stable.hold l.valid.shifted_inside
    exact f.shifted.keep l.valid.shifted (by rw [shift,List.length_map,sz];exact le_rfl) keep
  · exact f.differences.keep l.valid.denom (by rw [shift,List.length_map,len]; exact le_rfl)
      (stable.hold l.valid.denom_inside)

theorem AtBatch.agree (h : AtBatch c s) (g : AtBatch d t) (same : Public c d) :
    BatchInverse.RISCV64.Public (nested c s) (nested d t) := by
  refine ⟨?_,?_,?_⟩
  · change s.pc = t.pc
    rw [h.pc,g.pc,Context.child,Context.child,same.base]
  · change BatchInverse.RISCV64.layoutAt s = BatchInverse.RISCV64.layoutAt t
    rw [BatchInverse.RISCV64.layoutAt,BatchInverse.RISCV64.layoutAt,h.sp,g.sp,same.stack]
  · rw [h.request,g.request,same.req,Context.count,Context.count,same.base]

theorem Launch.batch_resource (h : Launch c .batch s u) (a : AtBatch c u)
    (f : Filled c.req z y m (view u) 0 ps ws) (len : ws.length = 4096) :
    BatchInverse.RISCV64.Resources (masked (nested c u)) :=
  a.resources (f.canonical len _) h.ret

theorem batch_return (p : BatchRun (nested c s) t es) : ChildReturn s t :=
  ⟨p.result.pc,p.result.stack,
    p.result.saved 2,
    p.result.saved 3,
    p.result.saved 4,
    p.result.saved 5,
    p.result.saved 6,
    p.result.saved 7,
    p.result.saved 8,
    p.result.saved 9,
    p.result.saved 10⟩

structure BatchDone (c : Context) (s t : CPU) (z y : Fr) (ps ws : List Fr) (m : Arm64.Memory)
    (es : List (List Access)) : Prop where
  path : c.Path s es t
  frame : Unchanged c.req c.frame (view s) (view t)
  running : Running c t
  pc : t.pc = link c.base .batch
  effect : ∃ n, Filled c.req z y m n 0 ps ws ∧ Inverted c.req c.count n (view t)

theorem Launch.inverted (h : Launch c .batch s u) (a : AtBatch c u)
    (f : Filled c.req z y m (view u) 0 ps ws) (run : BatchRun (nested c u) t es) :
    BatchDone c s t z y ps ws m (callEvents .batch s ++ es) := by
  obtain ⟨path,effect,stable,mem⟩ := a.returned run
  have r := h.resume (batch_return run) (h.active.step path stable)
  have pre : Unchanged c.req c.frame (view s) (view u) :=
    fun p hf _ => h.store p (mt (h.active.ready.layout.child p) hf)
  exact ⟨h.path.append path,pre.trans stable.frame,r.1,r.2,view u,f,effect,fun p live =>
    mem p (mt (h.active.ready.layout.child p) (h.active.ready.layout.apart p live))⟩

end Crypto.Kzg.ProofImpl.RISCV64
