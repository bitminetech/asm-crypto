import Proofs.BlsSimpleSwu.RISCVPairedSerial
import Proofs.BlsG2Uncompress.RISCVWalkSchedule

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsG2Uncompress.RISCV64 (TextImage Walk PolyImage)
open Crypto.BlsG2Uncompress.RISCV64 renaming Stable → Unchanged
open Crypto.BlsFp2Sgn0.RISCV64 (flagBytes flagOp flagEvents)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {base : Addr} {s t : CPU} {ev : List (List Access)}

theorem Replay.linked (run : Replay base s ev t) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay riscvInstructions base s ev t := by
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih

theorem text_at (c : Invocation base) (st : Unchanged c.cpu s) (i : Image) :
    TextImage i.bytes (i.address c.cpu) s :=
  TextImage.advance ⟨c.encoded i,(c.placed i).executable⟩ st

private def packedChunk (c : Array UInt8) : Bool :=
  c.size == if ((c[1]!.toBitVec).append (c[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

theorem sign_certified (i : BlsFp2Sgn0.RISCV64.Image) (poly : i.poly) : PolyImage i.bytes := by
  have packed : i.bytes.all packedChunk = true := by
    cases i with
    | beforeFlag | afterFlag => decide +kernel
    | flag => exact poly.elim
    | canonical j => cases j <;> decide +kernel
  exact ⟨⟨i.valid poly,i.certificate poly⟩,fun c hit => beq_iff_eq.mp (List.all_eq_true.mp packed c hit)⟩

theorem flag_sail : CheckedSailImage flagBytes := by
  refine ⟨by decide +kernel,?_⟩
  intro m profile i hi
  have zero : i = 0 := by change i < 1 at hi; omega
  subst i
  exact BlsFp2Sgn0.RISCV64.wrapper_certificate m profile (i := 29) (by decide +kernel)

theorem flag_walk (c : Invocation base) (st : Unchanged c.cpu s)
    (pc : s.pc = BlsFp2Sgn0.RISCV64.Image.flag.address (signAt c.cpu.pc)) :
    Walk s (flagEvents s) (flagOp.step s) := by
  let loc := BlsFp2Sgn0.RISCV64.Image.flag.address (signAt c.cpu.pc)
  have text : TextImage flagBytes loc s := text_at c st (.sign .flag)
  have check : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment flagBytes 0 [flagOp] = true := by decide +kernel
  have data : Crypto.AES128CTR.RISCV64.DataGrants [flagOp] s := by
    apply Crypto.AES128CTR.RISCV64.DataGrants.no_memory; decide +kernel
  have grants : CodeGrants flagBytes loc s := by
    refine ⟨c.alignedCode (.sign .flag),(allPerm_true_iff _ _ _ _).mpr ?_⟩
    intro n h
    exact (allPerm_true_iff _ _ _ _).mp text.executable n (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  have pos : s.pc = loc + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using pc
  exact .scalar text flag_sail (Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay check pos text.loaded grants data)

theorem sign_walk (c : Invocation base)
    (run : BlsFp2Sgn0.RISCV64.LinkedRun (signAt c.cpu.pc) s ev t)
    (st : Unchanged c.cpu s) : Walk s ev t := by
  induction run with
  | done => exact .nil _
  | @segment a b u i ops head rest poly part _ ih =>
    have path : Walk a head b := .poly (text_at c st (.sign i)) (sign_certified i poly) part
    exact path.append (ih (st.trans path.stable))
  | flag pc _ ih =>
    have path := flag_walk c st pc
    exact path.append (ih (st.trans path.stable))

theorem inverse_walk (c : Invocation base) {entry : Addr}
    {child : BlsFp2Inverse.RISCV64.Invocation entry}
    (addr : entry = inverseAt c.cpu.pc)
    (run : BlsFp2Inverse.RISCV64.Native child s ev t)
    (st : Unchanged c.cpu s) : Walk s ev t := by
  subst entry
  induction run with
  | empty => exact .nil _
  | @segment i _ _ _ _ check part => exact .scalar (text_at c st (.inverse i)) check part
  | inverse _ _ path => exact .inverse (.run _ path)
  | append _ _ first last =>
    have front := first st
    exact front.append (last (st.trans front.stable))

theorem Trail.walked (c : Invocation base) (path : Trail c.cpu s ev t)
    (st : Unchanged c.cpu s) : Walk s ev t := by
  induction path with
  | wrapper run => exact .scalar (text_at c st .wrapper) wrapper_sail run.linked
  | segment i check run => exact .scalar (text_at c st i) check run
  | sign run => exact sign_walk c run st
  | inverse addr _ run => exact inverse_walk c addr run st
  | walk run => exact run
  | append _ _ first last =>
    have front := first st
    exact front.append (last (st.trans front.stable))

theorem Path.walked (c : Invocation base) (path : Path c.cpu c.cpu ev t) : Walk c.cpu ev t :=
  path.trail.walked c (.refl _)

#print axioms Replay.linked
#print axioms text_at
#print axioms sign_certified
#print axioms flag_sail
#print axioms flag_walk
#print axioms sign_walk
#print axioms inverse_walk
#print axioms Trail.walked
#print axioms Path.walked

end Crypto.BlsSimpleSwu.RISCV64
