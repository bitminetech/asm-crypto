import Proofs.BlsSimpleSwu.X86Regular
import Proofs.BlsSimpleSwu.X86CopyReplay
import Proofs.BlsSimpleSwu.ARMCopyValue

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
open Crypto.BlsFp6Mul (reduced product_reduced)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsSimpleSwu.ARM64 (copied_first)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def candidateX (origin : Cpu) := firstX (denominator (scaled (parameter origin)))

theorem candidate_reduced (origin : Cpu) : reduced (candidateX origin) := by
  unfold candidateX firstX
  split <;> exact product_reduced _ _

structure FirstCopy (base : Val) (origin current : Cpu) : Prop extends
    LocalState base origin current 611 where
  scale : value origin current (.work 1) = scaled (parameter origin)
  first : value origin current (.work 3) = candidateX origin
  x : value origin current (.work 5) = candidateX origin


structure Copying (fast : Bool) (base : Val) extends Mapping fast base where
  grants : ∀ point, CopyAccess point authority (source base .denom cpu)

theorem copy_access (c : Copying fast base) (h : Cursor base c.cpu s off) (point : Bool) :
    CopyAccess point c.authority s := by
  have x := c.grants point
  have src : copySource point s = copySource point (source base .denom c.cpu) := by
    simp (config := {decide := true}) [copySource,source,Regs.get_set_ne,h.stack]
  have dst : copyTarget point s = copyTarget point (source base .denom c.cpu) := by
    simp (config := {decide := true}) [copyTarget,source,Regs.get_set_ne,h.stack,h.outputPointer]
  exact ⟨by rw [src]; exact x.readValid,by rw [dst]; exact x.writeValid,
    by rw [src,dst]; exact x.apart,by rw [src]; exact x.read,by rw [dst]; exact x.write⟩

def copied (point : Bool) (s : Cpu) := execute (copyBlock point) s

theorem OutputCopied.outside {point : Bool} (h : OutputCopied point s t)
    (access : CopyAccess point ra s) (p : Val)
    (outside : ¬(copyRegion (copyTarget point s) (words point)).Contains p) :
    t.mem.read p = s.mem.read p := by
  refine Crypto.ARM64.Imported.read8_of_cell (m := byteView t.mem) (before := byteView s.mem) p ?_
  rw [h.memory]
  exact BlsFp12Conjugate.copied_outside _ _ _ _ access.writeValid p outside

theorem first_copy_step (c : Copying fast base) (h : Candidate base c.cpu s)
    (done : OutputCopied false s (copied false s)) : FirstCopy base c.cpu (copied false s) := by
  have g := c.gate.geometry
  have src : copySource false s = (Operand.work 3).addr (layout c.cpu) :=
    congrArg (· + 288#64) h.cursor.stack
  have dst : copyTarget false s = (Operand.work 5).addr (layout c.cpu) :=
    congrArg (· + 480#64) h.cursor.stack
  have outside (p : Val) (away : ¬((Operand.work 5).region (layout c.cpu)).Contains p) :
      (copied false s).mem.read p = s.mem.read p := by
    apply done.outside (copy_access c h.cursor false)
    rw [dst]
    exact away
  have keep (a : Operand) (ne : Operand.work 5 ≠ a) :
      value c.cpu (copied false s) a = value c.cpu s a := by
    apply preserves_read g.layout_valid ne
    intro p _ away
    simp only [byteView, Arm64.Memory.ofFn, outside p away]
  have next : Cursor base c.cpu (copied false s) 611 := by
    refine ⟨?_,done.live,done.stack.trans h.cursor.stack,done.output.trans h.cursor.outputPointer,
      done.input.trans h.cursor.inputPointer,done.table.trans h.cursor.table⟩
    rw [done.pc,h.cursor.pc,BitVec.add_assoc]; rfl
  refine ⟨⟨next,?_,?_⟩,(keep _ (by decide)).trans h.scale,(keep _ (by decide)).trans h.value,?_⟩
  · intro p saved
    exact (outside p (fun hit => g.saved_work p ⟨work_inside g.layout_valid 5 hit,saved⟩)).trans (h.saved p saved)
  · intro p off
    exact (outside p (fun hit => off (g.work (work_inside g.layout_valid 5 hit)))).trans (h.frame p off)
  · change (readFp2 (byteView (copied false s).mem) ((Operand.work 5).addr (layout c.cpu))).values = _
    rw [done.memory,dst,src,copied_first _ _ _ (words false) (by decide) (by decide)]
    exact h.value

theorem paired_first_copy (a b : Copying fast base) (same : SamePublic a.cpu b.cpu)
    (ha : Candidate base a.cpu s) (hb : Candidate base b.cpu t) :
    ∃ ev, ev.length = (copyBlock false).length ∧
      Path fast base a.authority s ev (copied false s) ∧ Path fast base b.authority t ev (copied false t) ∧
      FirstCopy base a.cpu (copied false s) ∧ FirstCopy base b.cpu (copied false t) := by
  have stack := ha.cursor.stack.trans (same.work.trans hb.cursor.stack.symm)
  have dst := ha.cursor.outputPointer.trans (same.outputAddress.trans hb.cursor.outputPointer.symm)
  obtain ⟨events,left,right,x,y,len⟩ := copy_paired fast false s t ha.cursor.pc hb.cursor.pc
    (ha.toLocalState.loaded a.gate) (hb.toLocalState.loaded b.gate)
    a.gate.code b.gate.code ha.cursor.live hb.cursor.live stack dst
    (copy_access a ha.cursor false) (copy_access b hb.cursor false)
  exact ⟨events,len,.wrapper left,.wrapper right,first_copy_step a ha x,first_copy_step b hb y⟩

#print axioms candidate_reduced
#print axioms copy_access
#print axioms OutputCopied.outside
#print axioms first_copy_step
#print axioms paired_first_copy

end Crypto.BlsSimpleSwu.X86_64
