import Proofs.BlsFp2Sqrt.X86PowerStage

namespace Crypto.BlsFp2Sqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.BlsFpMul.X86_64 (readLimbs scratchRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpInverse.X86_64 (limbs_kept)
open Crypto.BlsFp2Inverse.X86_64 (spill_within)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside)

set_option maxRecDepth 18000

def scalarLeft {base : Val} (c : Invocation base) (i : Site) (s : Cpu) :=
  (readLimbs s.mem (operandArea base c.cpu (site i).secondArg).base).value

def scalarRight {base : Val} (c : Invocation base) (i : Site) (s : Cpu) :=
  (readLimbs s.mem (rightArea base c.cpu i).base).value

private theorem operand_not_link {base : Val} (c : Invocation base) (ptr : Pointer) :
    (nestedReturn c.cpu).Disjoint (operandArea base c.cpu ptr) := by
  cases ptr with
  | work j => exact return_apart c j
  | input j => exact fun p h => c.stackInput p ⟨return_inside c p h.1, coefficient_inside c j p h.2⟩
  | sqrtExponent => exact fun p h => c.exclusiveShared p (.inl (return_inside c p h.1)) (.inr (.inl (.inl h.2)))

private theorem right_not_link {base : Val} (c : Invocation base) (i : Site) :
    (nestedReturn c.cpu).Disjoint (rightArea base c.cpu i) := by
  unfold rightArea
  split
  · exact fun p h => c.exclusiveShared p (.inl (return_inside c p h.1)) (.inr (.inl (.inr (.inl h.2))))
  · exact operand_not_link c _

theorem relative_operands {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (reg : Entered c i s entry) (kind : scalarSites i) :
    (readLimbs entry.mem (entry.regs.get .rsi)).value = scalarLeft c i s ∧
      (readLimbs entry.mem (entry.regs.get .rdx)).value = scalarRight c i s := by
  have args := scalar_at reg kind
  have same (r : Region) (good : r.Valid) (wide : 48 ≤ r.bytes) (apart : (nestedReturn c.cpu).Disjoint r) :
      readLimbs entry.mem r.base = readLimbs s.mem r.base := by
    apply limbs_kept _ _ _ good wide
    intro p held
    rw [← byteView_read entry.mem p, ← byteView_read s.mem p]
    exact read8_of_cell p (entry_cells reg p (fun w => apart p ⟨w, held⟩))
  constructor
  · rw [args.lhs]
    exact congrArg Crypto.BlsFpNeg.Words.value
      (same _ (operand_readable c (site i).secondArg).extent (by rw [operand_size]) (operand_not_link c _))
  · rw [args.rhs]
    exact congrArg Crypto.BlsFpNeg.Words.value
      (same _ (scalar_right_readable c i).extent (by rw [right_size]) (right_not_link c i))

def ScalarStack (s : Cpu) : Region := multiplyStack s

structure ScalarUpdated {base : Val} (c : Invocation base) (i : Site) (before out : Cpu) (value : Nat) : Prop where
  result : workspace c.cpu out (destination i) = value
  pc : out.rip = resume i base
  pointers : Pointers c out
  live : out.ms = none
  context : Context c out
  firstFlag : out.regs.get .r12 = before.regs.get .r12
  secondFlag : out.regs.get .r13 = before.regs.get .r13
  frame : ∀ p, ¬(ScalarStack c.cpu).Contains p → ¬(slot c.cpu (destination i)).Contains p →
    out.mem.read p = before.mem.read p

private theorem nested_inside_multiply {base : Val} (c : Invocation base) (p : Val)
    (held : (nestedReturn c.cpu).Contains p) : (ScalarStack c.cpu).Contains p := by
  have shape : nestedReturn c.cpu = Crypto.HMACSHA256.regionSlice (ScalarStack c.cpu) 56 8 := by
    change (⟨(frame c.cpu).base+1008#64, 8⟩ : Region) = ⟨(frame c.cpu).base+952#64+56#64, 8⟩
    rw [BitVec.add_assoc]
    rfl
  have valid : (ScalarStack c.cpu).Valid :=
    Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c) (by change 952+64 ≤ 1264; decide)
  exact regionSlice_inside _ _ _ valid (by change 56 + 8 ≤ 64; decide) p (shape ▸ held)

private theorem finish {base : Val} {c : Invocation base} {i : Site} {s entry out : Cpu} {value : Nat}
    (r : Entered c i s entry) (effect : ScalarEffect c i entry out value) (ctx : Context c out) :
    ScalarUpdated c i s out value := by
  refine ⟨effect.result, effect.pc, effect.pointers, effect.live, ctx, ?_, ?_, ?_⟩
  · exact effect.firstFlag.trans r.firstFlag
  · exact effect.secondFlag.trans r.secondFlag
  intro p stable target
  have shape : BlsFpMul.X86_64.stackRegion entry = ScalarStack c.cpu := multiply_stack r
  have frame := effect.frame p (fun h => stable (shape ▸ spill_within entry p h)) target
  have call := entry_cells r p (fun h => stable (nested_inside_multiply c p h))
  rw [← byteView_read out.mem p, ← byteView_read s.mem p]
  exact read8_of_cell p (frame.trans call)

theorem multiply_wrapper {base : Val} {c d : Invocation base} (pub : SamePublic c d)
    {i : Site} (kind : (site i).routine = .multiply) {s t : Cpu} (a : AtCall c i s) (b : AtCall d i t)
    (rs : scalarRight c i s < modulus) (rt : scalarRight d i t < modulus) :
    ∃ x y events, events.length ≤ 2000 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧
      ScalarUpdated c i s x (BlsFpMul.referenceValue (scalarLeft c i s) (scalarRight c i s)) ∧
      ScalarUpdated d i t y (BlsFpMul.referenceValue (scalarLeft d i t) (scalarRight d i t)) := by
  have aReg := enter_effect c i s a.live a.pc a.pointers
  have bReg := enter_effect d i t b.live b.pc b.pointers
  have aa := relative_operands aReg (.inl kind)
  have bb := relative_operands bReg (.inl kind)
  obtain ⟨events, x, y, small, runS, runT, ctxS, ctxT, resS, resT⟩ :=
    paired_multiply pub kind a b (aa.2.symm ▸ rs) (bb.2.symm ▸ rt)
  have valS := multiplication_effect kind aReg resS
  have valT := multiplication_effect kind bReg resT
  rw [aa.1, aa.2] at valS
  rw [bb.1, bb.2] at valT
  exact ⟨_, _, events, small, runS, runT, finish aReg valS ctxS, finish bReg valT ctxT⟩

theorem addition_wrapper {base : Val} {c d : Invocation base} (pub : SamePublic c d)
    {i : Site} (kind : (site i).routine = .addition) {s t : Cpu} (a : AtCall c i s) (b : AtCall d i t)
    (ls : scalarLeft c i s < modulus) (rs : scalarRight c i s < modulus)
    (lt : scalarLeft d i t < modulus) (rt : scalarRight d i t < modulus) :
    ∃ x y events, events.length ≤ 2000 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧
      ScalarUpdated c i s x ((scalarLeft c i s + scalarRight c i s) % modulus) ∧
      ScalarUpdated d i t y ((scalarLeft d i t + scalarRight d i t) % modulus) := by
  have aReg := enter_effect c i s a.live a.pc a.pointers
  have bReg := enter_effect d i t b.live b.pc b.pointers
  have aa := relative_operands aReg (.inr kind)
  have bb := relative_operands bReg (.inr kind)
  obtain ⟨events, small, runS, runT, ctxS, ctxT, ⟨resS⟩, ⟨resT⟩, keptS, keptT⟩ :=
    paired_addition pub kind a b (aa.1.symm ▸ ls) (aa.2.symm ▸ rs) (bb.1.symm ▸ lt) (bb.2.symm ▸ rt)
  have valS := addition_effect kind aReg resS keptS (add_preserved (by decide) (by decide) _ aReg.live) (add_preserved (by decide) (by decide) _ aReg.live)
  have valT := addition_effect kind bReg resT keptT (add_preserved (by decide) (by decide) _ bReg.live) (add_preserved (by decide) (by decide) _ bReg.live)
  rw [aa.1, aa.2] at valS
  rw [bb.1, bb.2] at valT
  exact ⟨_, _, events, small, runS, runT, finish aReg valS ctxS, finish bReg valT ctxT⟩

theorem ScalarUpdated.next {base : Val} {c : Invocation base} {i j : Site} {s out : Cpu} {v : Nat}
    (upd : ScalarUpdated c i s out v) (adjacent : (site i).offset+5 = (site j).start) :
    AtCall c j out := by
  refine ⟨?_, upd.live, upd.pointers, upd.context⟩
  rw [upd.pc, resume, adjacent]

end Crypto.BlsFp2Sqrt.X86_64
