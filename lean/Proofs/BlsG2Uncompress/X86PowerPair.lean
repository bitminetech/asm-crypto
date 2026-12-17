import Proofs.BlsG2Uncompress.X86PowerEntry

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

variable {args trail : List Event}

theorem PowerStep.square_done (p : PowerStep fast base ra a ev s x .square)
    (room : PowerRoom fast base ra a)
    (h : Invoke fast base .square ra a s args t)
    (call : SquareCall fast (CallSite.square.target fast base) ra t trail u) :
    PowerStep fast base ra a (ev ++ args ++ trail) u x .cube ∧ coord a u 192 = squared x := by
  have child : LinkedReplay (powerFamily fast base) ra t trail u := (call.path.sumLeft _).sumRight _
  have keep := (call.writes h.child).coord_eq room.bounds room.lower (by decide) 0 (by decide) (by decide)
  refine ⟨⟨(p.path.append (wrapper_power h.path)).append child, h.after room.squareCall.code call.path call.frame,
    keep.trans ((h.child.coord_eq 0 (by decide)).trans p.value)⟩, ?_⟩
  have value := call.value
  simp only [h.child.step.second, h.child.step.first, CallSite.second, CallSite.first,
    h.child.before.stack] at value
  have zero := (h.child.coord_eq 0 (by decide)).trans p.value
  rw [coord_zero] at zero
  rw [zero] at value
  exact value

theorem square_paired (p : PowerStep fast base ra a ev s x .square) (q : PowerStep fast base rb b ev t x .square)
    (left : PowerRoom fast base ra a) (right : PowerRoom fast base rb b)
    (same : a.regs.get .rsp = b.regs.get .rsp) (valid : BlsG2Neg.ValidCoordinate x) :
    ∃ e u v, e.length ≤ ev.length + 4 + Crypto.BlsFp2SquareStandard.X86_64.traceCount fast ∧
      PowerStep fast base ra a e u x .cube ∧ PowerStep fast base rb b e v x .cube ∧
      coord a u 192 = squared x ∧ coord b v 192 = squared x := by
  obtain ⟨args, u, v, le, h, j⟩ := paired_invoke p.next q.next left.squareCall right.squareCall same
  obtain ⟨c, rfl, rfl⟩ := h.square_resources left p.value valid
  obtain ⟨d, rfl, rfl⟩ := j.square_resources right q.value valid
  obtain ⟨trail, m, n, count, one, two⟩ := square_pair c d (h.child.square_public j.child same)
  obtain ⟨pa, va⟩ := p.square_done left h one
  obtain ⟨pb, vb⟩ := q.square_done right j two
  refine ⟨_, _, _, ?_, pa, pb, va, vb⟩
  rw [List.length_append, List.length_append, count]
  omega

theorem PowerStep.cube_done (p : PowerStep fast base ra a ev s x .cube)
    (room : PowerRoom fast base ra a) (sq : coord a s 192 = squared x)
    (h : Invoke fast base .cube ra a s args t)
    (call : MulCall fast (CallSite.cube.target fast base) ra t trail u) :
    PowerStep fast base ra a (ev ++ args ++ trail) u x .add ∧ coord a u 288 = cubed x := by
  have child : LinkedReplay (powerFamily fast base) ra t trail u := (call.path.sumRight _).sumRight _
  have keep := (call.writes h.child).coord_eq room.bounds room.lower (by decide) 0 (by decide) (by decide)
  refine ⟨⟨(p.path.append (wrapper_power h.path)).append child, h.after room.mulCall.code call.path call.frame,
    keep.trans ((h.child.coord_eq 0 (by decide)).trans p.value)⟩, ?_⟩
  have value := call.value
  simp only [h.child.step.third, h.child.step.second, h.child.step.first, CallSite.third, CallSite.second, CallSite.first,
    h.child.before.stack] at value
  have zero := (h.child.coord_eq 0 (by decide)).trans p.value
  rw [coord_zero] at zero
  rw [zero, show (readFp2 (byteView t.mem) (a.regs.get .rsp + 192)).bytes = squared x from
    (h.child.coord_eq 192 (by decide)).trans sq] at value
  exact value

theorem cube_paired (p : PowerStep fast base ra a ev s x .cube) (q : PowerStep fast base rb b ev t x .cube)
    (left : PowerRoom fast base ra a) (right : PowerRoom fast base rb b)
    (same : a.regs.get .rsp = b.regs.get .rsp) (valid : BlsG2Neg.ValidCoordinate x)
    (sq : coord a s 192 = squared x) (sq' : coord b t 192 = squared x) :
    ∃ e u v, e.length ≤ ev.length + 4 + Crypto.BlsFp2MulStandard.X86_64.traceCount fast ∧
      PowerStep fast base ra a e u x .add ∧ PowerStep fast base rb b e v x .add ∧
      coord a u 288 = cubed x ∧ coord b v 288 = cubed x := by
  obtain ⟨args, u, v, le, h, j⟩ := paired_invoke p.next q.next left.mulCall right.mulCall same
  obtain ⟨c, rfl, rfl⟩ := h.mul_resources left p.value valid sq
  obtain ⟨d, rfl, rfl⟩ := j.mul_resources right q.value valid sq'
  obtain ⟨trail, m, n, count, one, two⟩ := mul_pair c d (h.child.mul_public j.child same)
  obtain ⟨pa, va⟩ := p.cube_done left sq h one
  obtain ⟨pb, vb⟩ := q.cube_done right sq' j two
  refine ⟨_, _, _, ?_, pa, pb, va, vb⟩
  rw [List.length_append, List.length_append, count]
  omega

def powerLimit (fast : Bool) := 20067 + 4 + Crypto.BlsFp2SquareStandard.X86_64.traceCount fast +
  4 + Crypto.BlsFp2MulStandard.X86_64.traceCount fast

theorem power_paired (pair : HeaderPair fast base ra rb a b)
    (left : ParseInputs fast base ra a) (right : ParseInputs fast base rb b)
    (pa : PowerRoom fast base ra a) (pb : PowerRoom fast base rb b)
    (head : FiniteHeader a) (same : a.regs.get .rbx = b.regs.get .rbx) {hi lo : FieldElement}
    (highOk : coefficient true a = some hi) (lowOk : coefficient false a = some lo) :
    ∃ e u v, e.length ≤ powerLimit fast ∧
      PowerStep fast base ra a e u ⟨lo, hi⟩ .add ∧ PowerStep fast base rb b e v ⟨lo, hi⟩ .add ∧
      coord a u 288 = cubed ⟨lo, hi⟩ ∧ coord b v 288 = cubed ⟨lo, hi⟩ := by
  obtain ⟨_, _, _, p, q, len, l, r, valid⟩ := parsed_paired pair left right head same highOk lowOk
  obtain ⟨_, _, _, n, sx, sy, x, y⟩ := square_paired (.start p left l) (.start q right r) pa pb pair.cursor.stack valid
  obtain ⟨_, _, _, m, cx, cy, a, b⟩ := cube_paired sx sy pa pb pair.cursor.stack valid x y
  refine ⟨_, _, _, ?_, cx, cy, a, b⟩
  unfold powerLimit
  omega

#print axioms PowerStep.square_done
#print axioms square_paired
#print axioms PowerStep.cube_done
#print axioms cube_paired
#print axioms power_paired

end Crypto.BlsG2Uncompress.X86_64
