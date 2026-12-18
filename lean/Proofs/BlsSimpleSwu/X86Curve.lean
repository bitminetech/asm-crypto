import Proofs.BlsSimpleSwu.X86FirstCopy
import Proofs.BlsSimpleSwu.X86CurveRoom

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
open Crypto.BlsSwuG.X86_64 (Public inputValue outputValue SerialResult paired instructionBound)
open Crypto.BlsSwuG.X86_64 hiding layout read Path frame incoming
open Crypto.BlsG2Uncompress.X86_64 (CallFrame native_limbs)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

variable {second : Bool}

def curveSite (second : Bool) : CallSite := if second then .curveTwo else .curveOne

structure CurveReady (base : Val) (a s : Cpu) (second : Bool) : Prop extends
    LocalState base a s (curveSite second).start where
  canonical : reduced (value a s (.work 5))

structure Evaluating (fast : Bool) (base : Val) extends Copying fast base where
  curves : ∀ b : Bool, @CurveRoom ⟨fast⟩ ((curveSite b).target fast base)
    authority (slots fast base (curveSite b) cpu)

def curveResult (origin current : Cpu) := BlsSwuG.referenceValue (value origin current (.work 5))

theorem AtChild.curve_src (h : AtChild fast base (curveSite second) a s t) :
    t.regs.get .rdi = (Operand.work 5).addr (layout a) := by
  rw [h.step.first]; cases second <;> simp only [curveSite,Bool.false_eq_true,if_false,if_true,CallSite.first,h.before.stack] <;> rfl

theorem AtChild.curve_dst (h : AtChild fast base (curveSite second) a s t) :
    t.regs.get .rsi = (Operand.work 4).addr (layout a) := by
  rw [h.step.second]; cases second <;> simp only [curveSite,Bool.false_eq_true,if_false,if_true,CallSite.second,h.before.stack] <;> rfl

theorem curve_read (l : BlsSwuG.Layout) (s : Cpu) (op : BlsSwuG.Operand) :
    BlsSwuG.X86_64.read l s.mem op = (readFp2 (byteView s.mem) (op.address l)).values := by
  simp only [BlsSwuG.X86_64.read,native_limbs]
  rfl

theorem AtChild.curve_x (h : AtChild fast base (curveSite second) a s t) (g : Geometry a) :
    inputValue t .x = value a s (.work 5) := by
  rw [inputValue,curve_read]
  change (readFp2 (byteView t.mem) (t.regs.get .rdi + 0#64)).values = _
  rw [h.curve_src,BitVec.add_zero,h.read g]
  rfl

variable [profile : FeatureProfile]

theorem Invoke.curve_resources (c : Evaluating hasADX base)
    (h : Invoke hasADX base (curveSite second) c.authority c.cpu s ev t)
    (p : CurveReady base c.cpu s second) :
    ∃ r : @Ambient.Call ⟨hasADX⟩ ((curveSite second).target hasADX base), r.authority = c.authority ∧ r.cpu = t := by
  apply (c.curves second).enter h.child.args h.child.step.pc h.child.step.live h.kept h.link
  have pc : t.rip + BitVec.ofInt 64 BlsSwuG.x86CurveDelta = (layout c.cpu).table := by
    rw [h.child.step.pc,CallSite.target,BitVec.add_assoc]
    change _ = c.cpu.rip + BitVec.ofNat 64 x86TableDelta
    rw [c.pc]
    have delta (b f : Bool) : BitVec.ofInt 64 ((curveSite b).delta f) +
        BitVec.ofInt 64 BlsSwuG.x86CurveDelta = BitVec.ofNat 64 x86TableDelta := by
      cases b <;> cases f <;> decide +kernel
    rw [delta]
  have coeffA : inputValue t .a = coefficient 0 := by
    rw [inputValue,curve_read]
    change (readFp2 (byteView t.mem) (t.rip + BitVec.ofInt 64 BlsSwuG.x86CurveDelta + 0#64)).values = _
    rw [pc]
    change (readFp2 (byteView t.mem) ((Operand.coeff 0).addr (layout c.cpu))).values = _
    rw [h.child.read c.gate.geometry]
    exact coefficient_read c.toInitial p.toLocalState 0
  have coeffB : inputValue t .b = coefficient 1 := by
    rw [inputValue,curve_read]
    change (readFp2 (byteView t.mem) (t.rip + BitVec.ofInt 64 BlsSwuG.x86CurveDelta + 96#64)).values = _
    rw [pc]
    change (readFp2 (byteView t.mem) ((Operand.coeff 1).addr (layout c.cpu))).values = _
    rw [h.child.read c.gate.geometry]
    exact coefficient_read c.toInitial p.toLocalState 1
  refine ⟨?_,coeffA,coeffB⟩
  intro i
  cases i with
  | x => rw [h.child.curve_x c.gate.geometry]; exact p.canonical
  | a => rw [coeffA]; exact encoded_reduced Aprime
  | b => rw [coeffB]; exact encoded_reduced Bprime

theorem curve_done {e : List Event} (g : Geometry a) (p : CurveReady base a s second)
    (c : @Ambient.Call ⟨hasADX⟩ ((curveSite second).target hasADX base))
    (h : Invoke hasADX base (curveSite second) c.authority a s ev c.cpu)
    (run : @BlsSwuG.X86_64.Path ⟨hasADX⟩ c.cpu (Ambient.clipped c).authority c.cpu e u)
    (call : SerialResult (Ambient.clipped c) u) :
    Path hasADX base c.authority s (ev ++ e) u ∧ Wrote base a s u (curveSite second) 4 (curveResult a s) := by
  have pc : c.cpu.rip = CallSite.curveOne.target hasADX base := by rw [h.child.step.pc]; cases second <;> rfl
  have frame : CallFrame c.cpu u := ⟨call.returns,call.stack,call.live,call.saved⟩
  refine ⟨(Path.wrapper h.path).append (.curve pc (Ambient.sub c) run),
    p.toLocalState.write g h.child frame ?_ ?_⟩
  · have res : outputValue c.cpu u = BlsSwuG.referenceValue (inputValue c.cpu .x) := call.value
    rw [h.child.curve_x g,outputValue,curve_read] at res
    change (readFp2 (byteView u.mem) (c.cpu.regs.get .rsi + 0#64)).values = _ at res
    rw [h.child.curve_dst,BitVec.add_zero] at res
    exact res
  · intro addr away other
    apply call.frame
    · exact fun hit => away (h.child.spill g 1416 (by decide) hit)
    · change ¬(Region.mk (c.cpu.regs.get .rsi) 96).Contains addr
      rw [h.child.curve_dst]
      rw [Operand.area] at other
      exact other

theorem paired_curve (a b : Evaluating hasADX base) (same : SamePublic a.cpu b.cpu)
    (ha : CurveReady base a.cpu s second) (hb : CurveReady base b.cpu t second) :
    ∃ events outA outB, events.length ≤ 4 + @instructionBound ⟨hasADX⟩ ∧
      Path hasADX base a.authority s events outA ∧ Path hasADX base b.authority t events outB ∧
      Wrote base a.cpu s outA (curveSite second) 4 (curveResult a.cpu s) ∧
      Wrote base b.cpu t outB (curveSite second) 4 (curveResult b.cpu t) := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState a.gate b.gate same
  have pub : Public u v := by
    refine ⟨?_,?_,?_,h.child.step.link.trans k.child.step.link.symm⟩
    · rw [h.child.curve_src,k.child.curve_src,same.layout_eq]
    · rw [h.child.curve_dst,k.child.curve_dst,same.layout_eq]
    · rw [h.child.stack,k.child.stack,same.work]
  obtain ⟨c,authA,rfl⟩ := h.curve_resources a ha
  obtain ⟨d,authB,rfl⟩ := k.curve_resources b hb
  obtain ⟨m,n,trail,count,l,r,x,y⟩ := paired (Ambient.clipped c) (Ambient.clipped d) pub
  rw [← authA] at h ⊢
  rw [← authB] at k ⊢
  obtain ⟨pa,sa⟩ := curve_done a.gate.geometry ha c h l x
  obtain ⟨pb,sb⟩ := curve_done b.gate.geometry hb d k r y
  refine ⟨_, _, _, ?_, pa, pb, sa, sb⟩
  rw [List.length_append]
  exact Nat.add_le_add len count

#print axioms AtChild.curve_src
#print axioms AtChild.curve_dst
#print axioms curve_read
#print axioms AtChild.curve_x
#print axioms Invoke.curve_resources
#print axioms curve_done
#print axioms paired_curve

end Crypto.BlsSimpleSwu.X86_64
