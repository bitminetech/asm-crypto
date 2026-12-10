import Proofs.BlsFpPow.RISCVStandardProductFrame
import Proofs.BlsFpPow.RISCVStandardProductPublic
import Proofs.BlsFpPow.RISCVStandardImages
import Proofs.BlsFpPow.RISCVStandardSeedValue

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult resultRegion leftRegion rightRegion)
open Crypto.BlsFpNeg (Words)
open Crypto.Poly1305.RISCV64 (Replay align_link)
open Crypto.HMACSHA256 (regionSlices_disjoint)

private theorem return_site_even (site : Site) : siteOffset site % 2 = 0 := by
  have all : ∀ i : Site, siteOffset i % 2 = 0 := by decide +kernel
  exact all site

theorem product_return_pc {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {answer : Words}
    (res : SerialResult (entryState base site s) (childOutput base site s) answer) :
    (childOutput base site s).pc = returnAddress base site := by
  have aligned : (returnAddress base site).toNat % 2 = 0 := by
    unfold returnAddress callAddress
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have baseEven := c.codeAligned
    have siteEven := return_site_even site
    omega
  change (childOutput base site s).pc = _
  exact res.pc.trans ((congrArg (fun link : Addr => link &&& ~~~(1 : Addr)) (entry_link base site s)).trans
    (align_link _ aligned))

theorem child_slot_disjoint {base : Addr} (c : Invocation base) (i : Slot) :
    (childStack c.cpu).Disjoint (slot c.cpu i) :=
  regionSlices_disjoint _ _ _ _ _ c.stack_valid (by change 80 ≤ 80 + 48 * i.val; omega)
    (by change 80 + 48 * i.val + 48 ≤ 1008; have := i.isLt; omega)

theorem product_other_slot {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y i : Slot}
    (args : ProductOperands c site s d x y) {answer : Words}
    (res : SerialResult (entryState base site s) (childOutput base site s) answer)
    (apart : (slot c.cpu d).Disjoint (slot c.cpu i)) :
    slotWords c.cpu (childOutput base site s) i = slotWords c.cpu s i := by
  apply ReadSame.limbs (r := slot c.cpu i) _ (slot_valid c i) (by change 48 ≤ 48; decide)
  intro p hit
  exact product_preserves c site args res p (fun h => child_slot_disjoint c i p ⟨h, hit⟩) (fun h => apart p ⟨h, hit⟩)

set_option maxRecDepth 16000 in
theorem product_word {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) {answer : Words}
    (res : SerialResult (entryState base site s) (childOutput base site s) answer) :
    slotWords c.cpu (childOutput base site s) d = answer ∧
      answer.value = Crypto.BlsFpMul.referenceValue (slotWords c.cpu s x).value (slotWords c.cpu s y).value := by
  obtain ⟨_, dest, left, right, _⟩ := child_geometry c site args
  have got := result_words res
  rw [dest] at got
  refine ⟨got, ?_⟩
  have predicts := result_right_left res (child_footprints c site args)
  have project (cpu : CPU) (link target : Addr) :
      ({ cpu.put 1#5 link with pc := target } : CPU).mem = cpu.mem := rfl
  have mem : (entryState base site s).mem = s.mem := project s (returnAddress base site) (calleeBase base)
  rw [left, right, mem] at predicts
  exact predicts

def productEvents (base : Addr) (site : Site) (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4]] ++ Crypto.Poly1305.RISCV64.observations Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (entryState base site s)

private theorem child_observation_count (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.Poly1305.RISCV64.observations, List.length_cons, ih]

theorem product_count (base : Addr) (site : Site) (s : CPU) :
    (productEvents base site s).length = Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 1 := by
  simp only [productEvents, List.cons_append, List.nil_append, List.length_cons, child_observation_count]

theorem product_stage_exact {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) (canon : @RightCanonical base c s y)
    (caller : CallerFrame c s) (pc : s.pc = callAddress base site) (images : Images base s) :
    ∃ answer, Native base s (productEvents base site s) (childOutput base site s) ∧ CallerFrame c (childOutput base site s) ∧
      SerialResult (entryState base site s) (childOutput base site s) answer := by
  obtain ⟨edge, body, answer, replay, res⟩ := call_path c site args canon pc images.wrapper images.product
    images.wrapPlacement images.productPlacement
  rw [replay.observations_eq] at replay
  have ready := images.wrapper_run edge
  have block := Native.product ready.product ready.productPlacement replay (.done _)
  have whole := Native.wrapper edge block
  exact ⟨answer, by simpa only [List.append_nil] using whole, product_frame c site args caller replay res, res⟩

theorem product_stage {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) (canon : @RightCanonical base c s y)
    (caller : CallerFrame c s) (pc : s.pc = callAddress base site) (images : Images base s) :
    ∃ trace answer, trace.length = Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode.length + 1 ∧
      Native base s trace (childOutput base site s) ∧ CallerFrame c (childOutput base site s) ∧
      SerialResult (entryState base site s) (childOutput base site s) answer := by
  obtain ⟨answer, run, after, facts⟩ := product_stage_exact c site args canon caller pc images
  exact ⟨_, answer, product_count base site s, run, after, facts⟩

end Crypto.BlsFpPow.RISCV64.Standard
