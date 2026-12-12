import Proofs.Ed25519PointDecode.RISCV64LateReject

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open PointEncode (Encoding)

def freezeSelection : Fin candidateStages.size := ⟨19, by decide⟩
def selectedOffset (corrected : Bool) : Nat := if corrected then 160 else 32

set_option maxRecDepth 16000 in
theorem freezeSelectionArguments {base : Addr} {s : CPU} (ctx : PrefixContext base root s)
    (pc : s.pc = base + 412#64) (corrected : Bool)
    (pointer : s.reg 18#5 = (localField s (selectedOffset corrected)).base) :
    PrefixArguments base s freezeSelection := by
  let i := freezeSelection
  have start : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC := pc
  have args := stage_argument_effect base i s start
  obtain ⟨left, right, _⟩ := stage_input_binding base s i start
  have inAddr : (childEntry s i).reg 10#5 = (localField s (selectedOffset corrected)).base := by
    change (childEntry s i).reg 10#5 = s.reg 18#5 + 0#64 at left
    simpa only [BitVec.add_zero, pointer] using left
  have outAddr : destination (childEntry s i) (stageAt i).call = (localField s 96).base := by
    change (childEntry s i).reg 11#5 = _
    exact right
  have ret : ((childEntry s i).reg 1#5).toNat % 2 = 0 := by
    have returnAddr : (childEntry s i).reg 1#5 = base + 420#64 := args.link
    rw [returnAddr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have h := ctx.placement.baseAligned
    change (base.toNat + 420) % 2 = 0
    omega
  have childAlign : (childBase base .freeze).toNat % 8 = 0 := by
    apply Crypto.Ed25519.PointEncode.ARM64.alignedOffset _ _ ctx.placement.baseAligned
    decide +kernel
  have srcValid : LocalSlot (.stack (selectedOffset corrected)) := by cases corrected <;> decide
  have source := ctx.placement.localSlots srcValid
  have target := ctx.placement.localSlots (arg := .stack 96) (by decide)
  have separated : (localField s 96).Disjoint (localField s (selectedOffset corrected)) := by
    apply ctx.placement.separateSlots (dst := .stack 96) (src := .stack (selectedOffset corrected))
      (by decide) srcValid
    cases corrected <;> decide
  have op : (stageAt i).call = .freeze := rfl
  refine ⟨args.memory, args.pc, childAlign, args.stack, args.stack.symm ▸ ctx.placement.stackAligned, ret, ?_, ?_, ?_⟩
  · change (Crypto.X25519.Add.fieldRegion (destination (childEntry s i) (stageAt i).call)).Valid ∧ _
    rw [outAddr]
    exact ⟨target.1, target.2.1, fun p hit => ⟨(target.2.2 p hit).1, args.memory.symm ▸ (target.2.2 p hit).2.2⟩⟩
  · change (Crypto.X25519.Add.fieldRegion ((childEntry s i).reg 10#5)).Valid ∧ _
    rw [inAddr, outAddr]
    exact ⟨source.1, source.2.1, (fun p hit => args.memory.symm ▸ (source.2.2 p hit).2.1), separated⟩
  · exact fun impossible => (impossible op).elim

set_option maxRecDepth 16000 in
theorem freezeSelectedRootSail {base : Addr} {root : BorrowScope} {s : CPU} {raw : Encoding}
    (ctx : PrefixContext base root s) (pc : s.pc = base + 412#64)
    (corrected : Bool) (pointer : s.reg 18#5 = (localField s (selectedOffset corrected)).base)
    (bytes : fieldAt s (localField s (selectedOffset corrected)).base = raw) :
    ∃ out events, BorrowedSailTrace root.protected s events out ∧ events.length ≤ fieldStageBound ∧
      PrefixContext base root out ∧ out.pc = base + 420#64 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      fieldAt out (localField out 96).base = freeze raw ∧
      (∀ p, ¬(localField s 96).Contains p → ¬(powerScratch s).Contains p →
        out.mem.cells p = s.mem.cells p) ∧ StageTrace base freezeSelection s events := by
  let i := freezeSelection
  have site : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC := pc
  let args := freezeSelectionArguments ctx pc corrected pointer
  obtain ⟨out, events, run⟩ :=
    runFreezePrefix (i := i) rfl args site (stagePC_even ctx.placement.baseAligned site)
      ctx.wrapper ctx.rights ctx.rootRAM (childText args ctx.freeze) ctx.separateFreeze
  obtain ⟨inAddr, outAddr, _⟩ := stage_input_binding base s i site
  change (childEntry s i).reg 10#5 = s.reg 18#5 + 0#64 at inAddr
  change (childEntry s i).reg 11#5 = (localField s 96).base at outAddr
  have val : fieldAt out ((childEntry s i).reg 11#5) = freeze (fieldAt s ((childEntry s i).reg 10#5)) := run.value
  rw [inAddr, BitVec.add_zero, pointer, bytes, outAddr] at val
  have stack : (localField out 96).base = (localField s 96).base := by simp only [localField, run.sp]
  refine ⟨out, events, run.sail, run.count, ctx.follow run.sail run.sp, run.pc, run.sp, run.output, run.sign,
    (congrArg (fieldAt out) stack).trans val, ?_, run.observed⟩
  intro p away nested
  apply run.keeps p _ nested
  change ¬(Crypto.X25519.Add.fieldRegion ((childEntry s i).reg 11#5)).Contains p
  rw [outAddr]
  exact away

end Crypto.Ed25519.PointDecode.RISCV64
