import Proofs.BlsSimpleSwu.X86InverseRoom

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2Inverse.X86_64 (Resources Public clipped family SerialResult paired widen_serial clipped_subset instructionBound)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {off : Nat} {ev : List Event}

inductive Inversion where
  | invZA | invA | invDen

def Inversion.site : Inversion → CallSite
  | .invZA => .invZA
  | .invA => .invA
  | .invDen => .invDen

def Inversion.lhs : Inversion → Operand
  | .invZA => .work 7
  | .invA => .coeff 0
  | .invDen => .work 3

def Inversion.target : Inversion → Fin 9
  | .invZA => 8
  | .invA => 7
  | .invDen => 7


theorem Inversion.separate (op : Inversion) : Operand.work op.target ≠ op.lhs := by
  cases op <;> decide

variable {op : Inversion}

structure InverseReady (base : Val) (origin current : Cpu) (op : Inversion) : Prop extends
    LocalState base origin current op.site.start where
  canonical : reduced (value origin current op.lhs)

def Inversion.result (op : Inversion) (origin current : Cpu) :=
  invert (value origin current op.lhs)

private theorem inv_value (x : BlsFp2Add.Coefficients) (h : BlsFp6Mul.reduced x.values) :
    BlsFp2Inverse.reference x.bytes = invert x.values := by
  simp only [invert, BlsFp2Inverse.reference, BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words,
    element_bytes _ h]
  rfl


theorem AtChild.inv_lhs (h : AtChild fast base op.site a s t) :
    t.regs.get .rdi = op.lhs.addr (layout a) := by
  rw [h.first]
  cases op <;> simp (config := {decide := true}) [Inversion.site, Inversion.lhs, CallSite.first,
    source, Regs.get_set_ne, Operand.addr, Operand.region, Layout.tableArea, Layout.workArea,
    regionSlice, layout]

theorem AtChild.inv_target (h : AtChild fast base op.site a s t) :
    t.regs.get .rsi = (Operand.work op.target).addr (layout a) := by
  rw [h.second]
  cases op <;> simp (config := {decide := true}) [Inversion.site, Inversion.target, CallSite.second,
    source, Regs.get_set_ne, Operand.addr, Operand.region, Layout.workArea,
    regionSlice, layout]


theorem Invoke.inv_resources (h : Invoke fast base op.site ra a s ev t)
    (room : InvRoom fast (op.site.target fast base) ra (slots fast base op.site a))
    (g : Geometry a) (ready : InverseReady base a s op) :
    ∃ c : Resources fast (op.site.target fast base), c.authority = ra ∧ c.cpu = t := by
  apply room.enter h.child.args h.child.step.pc h.child.step.live h.kept h.link
  rw [h.child.inv_lhs, h.child.read g]
  exact ready.canonical

theorem AtChild.inv_public (h : AtChild fast base op.site a s u)
    (k : AtChild fast base op.site b t v) (same : SamePublic a b) : Public u v := by
  refine ⟨?_, ?_, ?_, h.step.link.trans k.step.link.symm⟩
  · rw [h.inv_lhs,k.inv_lhs,same.layout_eq]
  · rw [h.inv_target,k.inv_target,same.layout_eq]
  · rw [h.stack,k.stack,same.work]

theorem inverse_done {e : List Event} (g : Geometry a) (r : InverseReady base a s op)
    (c : Resources fast (op.site.target fast base))
    (h : Invoke fast base op.site c.authority a s ev c.cpu)
    (run : LinkedReplay (family fast (op.site.target fast base)) (clipped c).authority (clipped c).cpu e u)
    (call : SerialResult (clipped c) u) :
    Path fast base c.authority s (ev ++ e) u ∧ Wrote base a s u op.site op.target (op.result a s) := by
  have part : Piece fast base (family fast (op.site.target fast base)) := by
    cases op <;> exact .inverse
  have frame : BlsG2Uncompress.X86_64.CallFrame c.cpu u :=
    ⟨call.returns,call.stack,call.live,call.saved⟩
  refine ⟨(Path.wrapper h.path).append (.linked part (widen_serial (clipped_subset c) run)),
    r.toLocalState.write g h.child frame ?_ ?_⟩
  · have res := call.value
    change (readFp2 (byteView u.mem) (c.cpu.regs.get .rsi)).values =
      BlsFp2Inverse.reference (readFp2 (byteView c.cpu.mem) (c.cpu.regs.get .rdi)).bytes at res
    rw [h.child.inv_lhs,h.child.inv_target,h.child.read g op.lhs,inv_value _ r.canonical] at res
    exact res
  · intro p away other
    apply call.frame
    · exact fun hit => away (h.child.spill g 1160 (by decide) hit)
    · change ¬(Region.mk (c.cpu.regs.get .rsi) 96).Contains p
      rw [h.child.inv_target]
      rw [Operand.area] at other
      exact other

theorem paired_inverse (ga : Gate fast base ra a) (gb : Gate fast base rb b) (same : SamePublic a b)
    (left : InvRoom fast (op.site.target fast base) ra (slots fast base op.site a))
    (right : InvRoom fast (op.site.target fast base) rb (slots fast base op.site b))
    (ha : InverseReady base a s op) (hb : InverseReady base b t op) :
    ∃ events outA outB, events.length ≤ 4 + instructionBound fast ∧
      Path fast base ra s events outA ∧ Path fast base rb t events outB ∧
      Wrote base a s outA op.site op.target (op.result a s) ∧
      Wrote base b t outB op.site op.target (op.result b t) := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState ga gb same
  obtain ⟨c,rfl,rfl⟩ := h.inv_resources left ga.geometry ha
  obtain ⟨d,rfl,rfl⟩ := k.inv_resources right gb.geometry hb
  obtain ⟨m,n,trail,count,l,r,x,y⟩ := paired (clipped c) (clipped d) (h.child.inv_public k.child same)
  obtain ⟨pa,sa⟩ := inverse_done ga.geometry ha c h l x
  obtain ⟨pb,sb⟩ := inverse_done gb.geometry hb d k r y
  refine ⟨_, _, _, ?_, pa, pb, sa, sb⟩
  rw [List.length_append]
  exact Nat.add_le_add len count

#print axioms Inversion.separate
#print axioms AtChild.inv_lhs
#print axioms AtChild.inv_target
#print axioms Invoke.inv_resources
#print axioms AtChild.inv_public
#print axioms inverse_done
#print axioms paired_inverse

end Crypto.BlsSimpleSwu.X86_64
