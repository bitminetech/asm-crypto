import Proofs.BlsSimpleSwu.X86Path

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
open Crypto.BlsG2Uncompress.X86_64 (CallFrame)
open Crypto.BlsFp6Mul.X86_64 (restrict restriction_subset permits_weaken)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def signSite (y : Bool) : CallSite := if y then .signY else .signU
def signSource (y : Bool) : Operand := if y then .work 6 else .input
def signOffset (y : Bool) : Nat := if y then 872 else 864
def signArea (a : Cpu) (y : Bool) := regionSlice (layout a).workArea (signOffset y) 8

structure SignReady (base : Val) (a s : Cpu) (y : Bool) : Prop extends
    LocalState base a s (signSite y).start where
  canonical : BlsFp6Mul.reduced (value a s (signSource y))

def signResult (a s : Cpu) (y : Bool) := sign (value a s (signSource y))

structure Signed (base : Val) (a s t : Cpu) (y : Bool) : Prop extends
    LocalState base a t ((signSite y).offset + 5) where
  bit : t.mem.readSize .q (signArea a y).base = signResult a s y
  keep : ∀ p, ¬(layout a).child.Contains p → ¬(signArea a y).Contains p → t.mem.read p = s.mem.read p

variable {y : Bool}

theorem sign_inside (g : Geometry a) {p : Val} (hit : (signArea a y).Contains p) :
    (layout a).workArea.Contains p :=
  regionSlice_inside _ (signOffset y) 8 g.layout_valid.work
    (by change signOffset y + 8 ≤ 880; cases y <;> decide) _ hit

theorem Signed.work (h : Signed base a s t y) (g : Geometry a) (i : Fin 9) :
    value a t (.work i) = value a s (.work i) := by
  have valid := Operand.valid g.layout_valid (.work i)
  rw [Operand.area] at valid
  apply congrArg BlsFp2Add.Coefficients.values
  apply BlsFp6Neg.fp2_bytes_agree _ _ valid
  intro p hit
  rw [← Operand.area] at hit
  have apart : ¬(signArea a y).Contains p := fun e =>
    regionSlices_disjoint _ (96 * i.val) 96 (signOffset y) 8 g.layout_valid.work
      (by cases y <;> simp [signOffset] <;> omega)
      (by change signOffset y + 8 ≤ 880; cases y <;> decide) p ⟨hit,e⟩
  have off : ¬(layout a).child.Contains p := fun e => Operand.apart g.layout_valid (.work i) p ⟨e,hit⟩
  simp only [byteView, Arm64.Memory.ofFn, h.keep p off apart]

theorem AtChild.sign_src (h : AtChild fast base (signSite y) a s t) :
    t.regs.get .rdi = (signSource y).addr (layout a) := by
  rw [h.step.first]
  cases y
  · exact h.before.inputPointer
  · exact congrArg (· + 576#64) h.before.stack

theorem AtChild.sign_dst (h : AtChild fast base (signSite y) a s t) :
    t.regs.get .rsi = (signArea a y).base := by
  rw [h.step.second]
  cases y
  · exact congrArg (· + 864#64) h.before.stack
  · exact congrArg (· + 872#64) h.before.stack

theorem AtChild.sign_value (h : AtChild fast base (signSite y) a s t) (g : Geometry a) :
    (readFp2 (byteView t.mem) (t.regs.get .rdi)).values = value a s (signSource y) := by
  rw [h.sign_src,h.read g]; rfl

theorem AtChild.sign_pc (h : AtChild fast base (signSite y) a s t) :
    t.rip = CallSite.signU.target fast base := by rw [h.step.pc]; cases y <;> rfl

theorem clipped_replay {ι : Type} {f : Crypto.X86_64.Linked.Family ι} {sc : BorrowScope}
    (run : LinkedReplay f (restrict ra sc) s ev t) : LinkedReplay f ra s ev t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken (restriction_subset ra sc) grants) ih

structure SignCall (fast : Bool) (base : Val) (rights : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  path : Path fast base rights s e t
  exit : CallFrame s t
  word : t.mem.readSize .q (s.regs.get .rsi) = sign (readFp2 (byteView s.mem) (s.regs.get .rdi)).values
  kept : ∀ p, ¬(Region.mk (s.regs.get .rsp - 280#64) 280).Contains p →
    ¬(Region.mk (s.regs.get .rsi) 8).Contains p → t.mem.read p = s.mem.read p

theorem sign_done {e : List Event} (g : Geometry a) (p : SignReady base a s y)
    (h : Invoke fast base (signSite y) ra a s ev t) (call : SignCall fast base ra t e u) :
    Path fast base ra s (ev ++ e) u ∧ Signed base a s u y := by
  have keep (q : Val) (off : ¬(layout a).child.Contains q) (away : ¬(signArea a y).Contains q) :
      u.mem.read q = t.mem.read q := by
    apply call.kept q (fun hit => off (h.child.spill g 280 (by decide) hit))
    rw [h.child.sign_dst]; exact away
  refine ⟨(Path.wrapper h.path).append call.path,
    p.toLocalState.advance g h.child call.exit (fun q off away => keep q off (fun hit => away (sign_inside g hit))),?_,
    fun q off away => (keep q off away).trans (h.child.outside g q off)⟩
  have bit := call.word
  rw [h.child.sign_dst, h.child.sign_value g] at bit
  exact bit

#print axioms sign_inside
#print axioms Signed.work
#print axioms AtChild.sign_src
#print axioms AtChild.sign_dst
#print axioms AtChild.sign_value
#print axioms AtChild.sign_pc
#print axioms clipped_replay
#print axioms sign_done

end Crypto.BlsSimpleSwu.X86_64
