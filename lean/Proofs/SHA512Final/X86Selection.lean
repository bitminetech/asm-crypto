import Proofs.SHA512Final.X86Padding
import Proofs.SHA512Blocks.X86OrdinaryFinalSelect

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText
  fragment_keepsOtherText observedDataGrants fragmentDataGrants_fromObservations)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64 hiding zeroPrefix_effect
open Crypto.SHA512Blocks.X86_64.Caller (paddingCount RepairedFinalPath RepairedFinalAccess
  chooseShort chooseShort_effect selectObserved)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.SHA512OneShot.X86_64 (zeroPrefix_effect ZeroInput)
open Crypto.X86_64.FieldReplay (loaded)

private theorem countGap (ctx : Val) (i : Fin 8) :
    128 ≤ (ctx + 64#64 + BitVec.ofNat 64 i.val - (ctx + 72#64)).toNat := by
  have cancel (p k : Val) : p + 64#64 + k - (p + 72#64) = k - 8#64 := by bv_omega
  rw [cancel]
  exact (show ∀ j : Fin 8, 128 ≤ (BitVec.ofNat 64 j.val - 8#64).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
private theorem zeroReg (start : Cpu) (first : Nat) (input : ZeroInput start first)
    (r : GPR) (different : r ≠ .rcx) (n : Nat) (fit : first + n ≤ 128) :
    (zeroPrefix start n).regs.get r = start.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let current := zeroPrefix start n
    have view := zeroPrefix_effect start first input n (by omega)
    have more : (current.regs.get .rcx).toNat < 128 := by
      rw [show current.regs.get .rcx = _ from view.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : first + n < 2^64)]
      omega
    have one := zeroIteration_keepsReg current view.live more
      (by rw [show current.rip = _ from view.pc]; exact input.head)
      (by rw [show current.rip = _ from view.pc]; exact input.tail) r different
    exact one.trans (ih (by omega))

def selected (s : Cpu) (input : Input) := run chooseShort (padded s input)

structure Selection (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop where
  choose : RepairedFinalAccess base authority (padded s input) chooseShort
  paddedPC : (padded s input).rip = base + 59#64
  paddedContext : (padded s input).regs.get .rbx = s.regs.get .rdi
  paddedLive : (padded s input).ms = none
  path : RepairedFinalPath base authority s (selected s input)
  text : loaded final base (selected s input)
  cursor : (selected s input).rip = base + (if input.count.toNat % 128 < 112 then 115#64 else 73#64)
  context : (selected s input).regs.get .rbx = s.regs.get .rdi
  buffer : (selected s input).regs.get .r12 = s.regs.get .rdi + 72#64
  output : (selected s input).regs.get .rbp = s.regs.get .rsi
  stack : (selected s input).regs.get .rsp = s.regs.get .rsp - 56#64
  live : (selected s input).ms = none
  count : (selected s input).mem.readSize .q (s.regs.get .rdi + 64#64) = input.count
  memory : (selected s input).mem = (zeroPrefix (finalMarked s) (paddingCount input.count)).mem
  outside : ∀ p, 128 ≤ (p - (s.regs.get .rdi + 72#64)).toNat →
    (selected s input).mem.read p = (finalSaved s).mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem selection {base authority s input} (entry : Entry base authority s input) :
    Selection base authority s input := by
  let marked := finalMarked s
  let n := paddingCount input.count
  let middle := zeroPrefix marked n
  let pad := padded s input
  have view := opening entry
  have ready := buffer_admitted entry
  have loaded := padding entry
  have total : first input + n = 128 := by
    unfold first n paddingCount
    have := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
    omega
  have effect := zeroPrefix_effect marked (first input) ready.input n total.le
  have ended := zeroTest_effect middle effect.live (by rw [show middle.rip = _ from effect.pc]; exact ready.input.tail)
  have stop : ¬(middle.regs.get .rcx).toNat < 128 := by
    rw [show middle.regs.get .rcx = _ from effect.index, total]
    decide
  have pc : pad.rip = base + 59#64 := by
    rw [show pad.rip = _ from ended.pc, if_neg stop, show middle.rip = _ from effect.pc, ready.pc, BitVec.add_assoc]
    rfl
  have ctx : pad.regs.get .rbx = s.regs.get .rdi :=
    (congrArg (·.get .rbx) ended.regs).trans ((zeroReg marked _ ready.input .rbx (by decide) n total.le).trans view.state)
  have loc : marked.regs.get .r12 = s.regs.get .rdi + 72#64 :=
    view.marker.buffer.trans (congrArg (· + 72#64) (savedContext s entry.live))
  have buf : pad.regs.get .r12 = s.regs.get .rdi + 72#64 :=
    (congrArg (·.get .r12) ended.regs).trans (effect.buffer.trans loc)
  have out : pad.regs.get .rbp = s.regs.get .rsi :=
    (congrArg (·.get .rbp) ended.regs).trans ((zeroReg marked _ ready.input .rbp (by decide) n total.le).trans view.output)
  have sp : pad.regs.get .rsp = s.regs.get .rsp - 56#64 :=
    (congrArg (·.get .rsp) ended.regs).trans (effect.stack.trans view.stack)
  have wc : pad.mem.readSize .q (s.regs.get .rdi + 64#64) = input.count := by
    refine Eq.trans ?_ view.count
    apply Mem.readN_congr _ _ _ 8
    intro i fit
    let p := s.regs.get .rdi + 64#64 + BitVec.ofNat 64 i
    have separated : 128 ≤ (p - marked.regs.get .r12).toNat := by
      rw [loc]
      exact countGap (s.regs.get .rdi) ⟨i, fit⟩
    have pure : marked.mem.read p = (finalSaved s).mem.read p := by
      rw [show marked.mem = _ from view.marker.memory]
      apply Mem.read_write_ne
      rw [← view.marker.buffer]
      intro eq
      have distance := separated
      rw [eq, address_delta, markerOffset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at distance
      · exact Nat.not_lt_of_ge distance (Nat.mod_lt _ (by decide))
      · exact (Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide)
    exact (congrArg (fun mem : Mem => mem.read p) ended.memory).trans
      ((effect.preserved p (.inr (total ▸ separated))).trans pure)
  have count : pad.mem.readSize .q (pad.regs.get .rbx + 64#64) = input.count :=
    (congrArg (fun p => pad.mem.readSize .q (p + 64#64)) ctx).trans wc
  have target (_ : (input.count &&& 127#64).toNat < 112) : canonical (pad.rip + 56#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact (entry.code.code 115 (by decide +kernel)).1
  have branch := chooseShort_effect pad input.count ended.live count target
  have data : observedDataGrants authority chooseShort pad := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      change i ∈ [_, _, _, _] at member
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    · intro event present a used p hit
      have recorded : a ∈ (blockObservation chooseShort pad).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, used⟩
      rw [selectObserved pad ended.live, List.mem_singleton] at recorded
      subst a
      obtain ⟨i, fit, _⟩ := hit
      change i < 8 at fit
      subst p
      rw [ctx, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
      exact entry.contextRead _ (caller_region_contains_offset _ entry.contextValid _
        (by change 64 + i < 200; omega))
  have choose : RepairedFinalAccess base authority pad chooseShort :=
    fragmentPlacement_fromText (show checkedFragment seedDecode final 59 chooseShort = true by decide +kernel)
      pc loaded.text entry.code data branch.live
  have branchPC : (selected s input).rip = base + (if input.count.toNat % 128 < 112 then 115#64 else 73#64) := by
    rw [show (selected s input).rip = _ from branch.cursor, pc, markerOffset, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide)), BitVec.add_assoc]
    split <;> rfl
  refine ⟨choose, pc, ctx, ended.live, loaded.path.trans (MachineSeedPath.fragment choose), fragment_keepsOtherText choose entry.code loaded.text,
    branchPC, branch.context.trans ctx, branch.buffer.trans buf, branch.output.trans out, branch.stack.trans sp,
    branch.live, (congrArg (fun m : Mem => m.readSize .q (s.regs.get .rdi + 64#64)) branch.memory).trans wc, branch.memory.trans ended.memory, ?_⟩
  intro p far
  have gap : 128 ≤ (p - marked.regs.get .r12).toNat := by rw [loc]; exact far
  have pure : marked.mem.read p = (finalSaved s).mem.read p := by
    rw [show marked.mem = _ from view.marker.memory]
    apply Mem.read_write_ne
    rw [← view.marker.buffer]
    intro eq
    have distance := gap
    rw [eq, address_delta, markerOffset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at distance
    · exact Nat.not_lt_of_ge distance (Nat.mod_lt _ (by decide))
    · exact (Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide)
  exact (congrArg (fun m : Mem => m.read p) branch.memory).trans
    ((congrArg (fun m : Mem => m.read p) ended.memory).trans
      ((effect.preserved p (.inr (total ▸ gap))).trans pure))

end Crypto.SHA512Final.X86_64
