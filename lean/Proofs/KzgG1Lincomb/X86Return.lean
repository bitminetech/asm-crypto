import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.X86Calls

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


variable {op : Site} {u : Cpu} {es : Events}

structure Returned (w : Session) (b : Bool) (op : Site) (c : Cursor) (s t : Cpu) : Prop
    extends w.Here b t (site op + 5) where
  frame : Frame w.frame (op.dest w.req w.frame c) (view s) (view t)
  value : ChildResult w.req w.frame c (view s) (view t) op
  cur : counter t = counter s
  win : window t = window s
  ptr : pointer t = pointer s
  factor : factorBase t = factorBase s
  run : running w.req s → running w.req t

theorem Launch.restore (h : w.Launch b op c s u) (z : w.Shared)
    (pre : w.Here b s (site op)) (call : a.Child b op c u es t) :
    w.Returned b op c s t := by
  have r := call.kept
  have valid := h.incoming.valid
  have active := h.incoming.active.step call.ready (.child w.layout valid call.frame call.perm)
  have core : w.Core b t := ⟨active,r.live,r.stack.trans (h.stack.trans pre.stack),
    r.vals.trans (h.result.trans pre.result),r.count.trans (h.points.trans pre.points),
    r.roots.trans (h.count.trans pre.count),
    r.index.trans (h.buf.trans pre.buf),r.depth.trans (h.temp.trans pre.temp)⟩
  have frame : Frame w.frame (op.dest w.req w.frame c) (view s) (view t) :=
    fun p hp hq => (call.frame p hp hq).trans (h.store p hp)
  refine ⟨⟨core,r.pc.trans h.incoming.linkReg⟩,frame,(pass w.layout valid h.store).2 _ call.result,
    r.stride.trans h.cursor,?_,?_,?_,?_⟩
  all_goals have g := kept_workspace w.layout valid frame
  · exact z.locals_preserved pre.toCore core g (i := 8) (by decide)
  · exact z.locals_preserved pre.toCore core g (i := 16) (by decide)
  · simpa [factorBase,word] using z.locals_preserved pre.toCore core g (i := 0) (by decide)
  · exact fun _ => trivial

theorem Family.call (a : Family w) (z : w.Shared) (permit : w.Permission)
    (services : a.Callees) (op : Site) (hc : c.Valid w.req.n op)
    (h : ∀ b, w.Here b (S b) (site op))
    (params : ∀ b, Params w.req w.frame c op (S b))
    (input : ∀ b, ChildInputs w.req w.frame c (view (S b)) op) :
    ∃ T, a.Travel S T a.cost ∧ ∀ b, w.Returned b op c (S b) (T b) := by
  let U : States := fun b => entered w.adx w.base op (S b)
  have launch (b : Bool) : w.Launch b op c (S b) (U b) :=
    (h b).launch permit hc (params b) (input b)
  have enter : a.Travel S U 1 := a.local_path (events := fun b => w.jumpTrace op (S b))
    (fun b => (h b).jump_path permit) (jump_public (h false) (h true)) (le_refl _)
  obtain ⟨e,p,le⟩ := enter
  obtain ⟨f,T,cf,g⟩ := services.invoke (U := U) op (fun b => (launch b).incoming)
  exact ⟨T,⟨e++f,fun b => a.append (p b) (g b).run,by rw [List.length_append];omega⟩,
    fun b => (launch b).restore z (h b) (g b)⟩

#print axioms Family.call
end Session
end Crypto.Kzg.G1Lincomb.X86_64
