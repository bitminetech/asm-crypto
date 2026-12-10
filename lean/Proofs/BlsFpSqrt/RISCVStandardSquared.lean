import Proofs.BlsFpSqrt.RISCVStandardSquareChild
import Proofs.BlsFpPow.RISCVStandardProductResult
namespace Crypto.BlsFpSqrt.RISCV64.Standard
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Replay execute CodeGrants fragment_replay)
open Crypto.BlsFpPow.RISCV64.Standard (result_saved result_words result_right_left)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (stagedCode)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint regionSlice_valid)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_pc view_register view_mem)

def squareValue (s : CPU) : Nat :=
  let root := Fp.powNat (toFp (inputValue s)) exponent
  fromFp (root * root)

structure Squared {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = base + 58#64
  stack : out.reg 2#5 = (candidateArea c.cpu).base
  input : out.reg 18#5 = (inputArea c.cpu).base
  output : out.reg 9#5 = (outputArea c.cpu).base
  value : (readLimbs out.mem (squareArea c.cpu).base).value = squareValue c.cpu
  candidate : (readLimbs out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  permission : ∀ p, out.mem.perm p = c.cpu.mem.perm p
  read : ∀ p n, c.cpu.mem.canRead p n = true → out.mem.canRead p n = true
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.cells p = (powerEntry base c.cpu).mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem square_serial {base : Addr} {c : Invocation base} {s : CPU} (pow : Powered c s) :
    ∃ out events, Replay Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base 1) (squareEntry base s)
      stagedCode events out ∧ Squared c s out ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p := by
  let child := squareInvocation c pow
  let inner := child.cpu
  have args := square_entry pow
  have ⟨vs, vo, vl, vr, vc⟩ := square_view_regions base s
  have ⟨ss, so, sl, sr, sc⟩ := square_regions pow
  obtain ⟨answer, effect⟩ := Crypto.BlsFpMul.RISCV64.StandardCall.serial_effect inner child.inputs
  have rights : CodeGrants Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base 1) inner := by
    refine ⟨child.codeAlign, ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i fits
    exact (allPerm_true_iff _ _ _ _).mp child.executable i (by
      change i < Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2
      omega)
  have atSite : inner.pc = calleeBase base 1 + BitVec.ofNat 64 0 := by simpa using child.pc
  obtain ⟨events, run⟩ := fragment_replay Crypto.BlsFpMul.RISCV64.StandardCall.image_checked atSite child.code rights
    (Crypto.BlsFpMul.RISCV64.StandardCall.call_grants _ child.data)
  have initial : inner = view (squareScope base s) (squareEntry base s) := by rfl
  obtain ⟨actual, replay, seen, remains⟩ := restore_poly (scope := squareScope base s) run (squareEntry base s) initial
  have native := result_right_left effect child.regions
  have observed := result_words effect
  rw [seen] at observed
  change readLimbs (view (squareScope base s) actual).mem
    (Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion inner).base = answer at observed
  rw [initial] at observed
  change readLimbs (view (squareScope base s) actual).mem (Crypto.BlsFpMul.RISCV64.StandardCall.resultRegion (narrowedSquare base s)).base = answer at observed
  rw [vo, so, view_mem, keeps_values] at observed
  have source : (readLimbs inner.mem (candidateArea c.cpu).base).value = candidateValue c.cpu := by
    change (readLimbs (restrictMem (squareScope base s) (squareEntry base s).mem) _).value = _
    rw [keeps_values, args.mem, pow.value]
  rw [initial] at native
  change answer.value = Crypto.BlsFpMul.referenceValue (readLimbs (narrowedSquare base s).mem (Crypto.BlsFpMul.RISCV64.StandardCall.leftRegion (narrowedSquare base s)).base).value (readLimbs (narrowedSquare base s).mem (Crypto.BlsFpMul.RISCV64.StandardCall.rightRegion (narrowedSquare base s)).base).value at native
  have sourceView : (readLimbs (narrowedSquare base s).mem (candidateArea c.cpu).base).value = candidateValue c.cpu := by
    change (readLimbs (view (squareScope base s) (squareEntry base s)).mem _).value = _
    rw [← initial]
    exact source
  rw [vl, sl, vr, sr, sourceView] at native
  have memory (x : Addr) (stack : ¬(productStack c.cpu).Contains x) (result : ¬(squareArea c.cpu).Contains x) :
      actual.mem.cells x = s.mem.cells x := by
    have away : ¬(squareScope base s).exclusive x := by
      intro own
      rcases own with dest | scratch
      · exact result (so ▸ dest)
      · exact stack (ss ▸ scratch)
    exact (remains x away).trans (congrArg (·.cells x) args.mem)
  have values : ReadSame actual.mem s.mem (candidateArea c.cpu) := by
    intro x h
    apply memory
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 928 80 1008 48 c.frame_valid
        (by decide) (by change 1008 + 48 ≤ 1216; decide) x ⟨yes, h⟩
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 1008 48 1056 48 c.frame_valid
        (by decide) (by change 1056 + 48 ≤ 1216; decide) x ⟨h, yes⟩
  have returnPC : actual.pc = base + 58#64 := by
    have final := effect.pc
    rw [seen, view_pc, initial, view_register] at final
    change actual.pc = (squareEntry base s).reg 1#5 &&& ~~~(1 : Addr) at final
    rw [args.link] at final
    have even : (base + 58#64).toNat % 2 = 0 := by
      rw [BitVec.toNat_add]
      change ((base.toNat + 58) % 2 ^ 64) % 2 = 0
      have align := c.codeAligned
      omega
    exact final.trans (Crypto.Poly1305.RISCV64.align_link _ even)
  have stack := effect.stack
  have saved18 := result_saved effect child.regions 18 (by decide)
  have saved9 := result_saved effect child.regions 9 (by decide)
  rw [seen, view_register, initial, view_register] at stack
  change actual.reg 2#5 = (squareEntry base s).reg 2#5 at stack
  rw [args.stack] at stack
  rw [seen, view_register, initial, view_register] at saved18
  change actual.reg 18#5 = (squareEntry base s).reg 18#5 at saved18
  rw [args.savedInput] at saved18
  rw [seen, view_register, initial, view_register] at saved9
  change actual.reg 9#5 = (squareEntry base s).reg 9#5 at saved9
  rw [args.savedOutput] at saved9
  refine ⟨actual, events, replay, ⟨returnPC, stack.trans (candidate_address c.cpu).symm,
    saved18, saved9, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [observed, native]
    exact (Crypto.BlsFpPow.encoded_product _ _).symm
  · rw [values.limbs (regionSlice_valid _ _ _ c.frame_valid (by change 1008 + 48 ≤ 1216; decide))
      (by change 48 ≤ 48; decide)]
    exact pow.value
  · intro p
    rw [Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm replay p, args.mem, pow.permission]
  · intro p n grant
    apply poly_read replay
    rw [args.mem]
    exact pow.read p n grant
  · intro p inside
    apply Eq.trans _ (pow.saved p inside)
    apply memory
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 928 80 1104 104 c.frame_valid
        (by decide) (by change 1104 + 104 ≤ 1216; decide) p ⟨yes, inside⟩
    · exact fun yes => regionSlices_disjoint (frame c.cpu) 1056 48 1104 104 c.frame_valid
        (by decide) (by change 1104 + 104 ≤ 1216; decide) p ⟨yes, inside⟩
  · intro p away
    apply Eq.trans _ (pow.frame p away)
    apply memory
    · exact fun yes => away (regionSlice_inside _ _ _ c.frame_valid (by change 928 + 80 ≤ 1216; decide) _ yes)
    · exact fun yes => away (regionSlice_inside _ _ _ c.frame_valid (by change 1056 + 48 ≤ 1216; decide) _ yes)
  · intro e member a belongs p output wrote
    have bounds := run.borrowed_accesses child.permissions e member a belongs
    have own : (squareScope base s).exclusive p := by
      have same := bounds.2.1 p wrote
      change (Crypto.BlsFpMul.RISCV64.StandardCall.scope (calleeBase base 1) inner).exclusive p at same
      rw [initial, square_view_scope] at same
      exact same
    rcases own with dst | scratch
    · have inside : (frame c.cpu).Contains p := regionSlice_inside _ _ _ c.frame_valid
        (by change 1056 + 48 ≤ 1216; decide) p (show (squareArea c.cpu).Contains p from so ▸ dst)
      exact c.stackOutput p ⟨inside, output⟩
    · have inside : (frame c.cpu).Contains p := regionSlice_inside _ _ _ c.frame_valid
        (by change 928 + 80 ≤ 1216; decide) p (show (productStack c.cpu).Contains p from ss ▸ scratch)
      exact c.stackOutput p ⟨inside, output⟩
end Crypto.BlsFpSqrt.RISCV64.Standard
