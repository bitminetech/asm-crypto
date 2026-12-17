import Proofs.BlsG2Uncompress.X86AddRoom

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

open Crypto.BlsFp2AddStandard.X86_64
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Add (Coefficients)

open Crypto.X86_64.Linked (sumFamily)

abbrev CurveImage (fast : Bool) := PowerImage fast ⊕ Crypto.BlsFp2AddStandard.X86_64.ImageId

def curveFamily (fast : Bool) (base : Val) : Family (CurveImage fast) :=
  sumFamily (powerFamily fast base) (Crypto.BlsFp2AddStandard.X86_64.family fast (CallSite.add.target fast base))

structure Radicand (fast : Bool) (base : Val) (ra : Authority) (a : Cpu)
    (ev : List Event) (t : Cpu) (x : Element) : Prop where
  path : LinkedReplay (curveFamily fast base) ra a ev t
  next : Reached fast base CallSite.sqrt.start ra a t
  value : coord a t 0 = x
  radicand : coord a t 192 = rhs x

theorem PowerStep.add_done {args trail : List Event} (p : PowerStep fast base ra a ev s x .add)
    (room : AddInputs fast base ra a) (cube : coord a s 288 = cubed x) (h : Invoke fast base .add ra a s args t)
    (call : AddCall fast (CallSite.add.target fast base) ra t trail u) :
    Radicand fast base ra a (ev ++ args ++ trail) u x := by
  have keep := (call.writes h.child).coord_eq room.bounds (by have := room.bounds.lower; omega)
    (by decide) 0 (by decide) (by decide)
  refine ⟨((p.path.append (wrapper_power h.path)).sumLeft _).append (call.path.sumRight _),
    h.after room.call.code call.path call.frame,
    keep.trans ((h.child.coord_eq 0 (by decide)).trans p.value), ?_⟩
  have value := call.value
  have literal := room.room.literal_at h.child.slots h.kept
  rw [h.cube_at cube, literal] at value
  simp only [h.child.step.third, CallSite.third, h.child.before.stack] at value
  exact value

theorem radicand_paired (p : PowerStep fast base ra a ev s x .add) (q : PowerStep fast base rb b ev t x .add)
    (l : AddInputs fast base ra a) (r : AddInputs fast base rb b) (same : a.regs.get .rsp = b.regs.get .rsp)
    (cube : coord a s 288 = cubed x) (cube' : coord b t 288 = cubed x) :
    ∃ e u v, e.length ≤ ev.length + 4 + Crypto.BlsFp2AddStandard.X86_64.stepCount ∧
      Radicand fast base ra a e u x ∧ Radicand fast base rb b e v x := by
  obtain ⟨args, u, v, le, h, j⟩ := paired_invoke p.next q.next l.call r.call same
  obtain ⟨c, rfl, rfl⟩ := h.add_resources l cube
  obtain ⟨d, rfl, rfl⟩ := j.add_resources r cube'
  obtain ⟨trail, m, n, count, one, two⟩ := add_pair c d (h.child.add_public j.child same)
  refine ⟨_, _, _, ?_, p.add_done l cube h one, q.add_done r cube' j two⟩
  rw [List.length_append, List.length_append, count]
  omega

#print axioms PowerStep.add_done
#print axioms radicand_paired

end Crypto.BlsG2Uncompress.X86_64
