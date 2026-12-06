import Proofs.BlsFpSqrt.X86SquareCall
import Proofs.BlsFpPow.X86ProductStage

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event byteView_read64)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Cryptography.Bls (Fp)

def squareValue (s : Cpu) : Nat :=
  let root := Fp.powNat (toFp (inputValue s)) exponent
  fromFp (root * root)

structure Squared {base : Val} (c : Invocation base) (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = base + 54#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 152#64
  savedInput : out.regs.get .rbp = (inputArea c.cpu).base
  savedOutput : out.regs.get .rbx = (outputArea c.cpu).base
  value : (readLimbs out.mem (squareArea c.cpu).base).value = squareValue c.cpu
  candidate : (readLimbs out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.read p = (pushedMemory c.cpu 6).read p
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem candidate_before {base : Val} {c : Invocation base} {s : Cpu} (p : Powered c s) :
    readLimbs (squareEntry base s).mem (candidateArea c.cpu).base =
      readLimbs s.mem (candidateArea c.cpu).base := by
  refine limbs_kept _ _ _ (regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide))
    (by change 48 ≤ 48; decide) ?_
  intro x within
  exact square_entry_unchanged p x (fun writes =>
    regionSlices_disjoint (frame c.cpu) 936 8 944 48 c.frame_valid
      (by decide) (by change 944 + 48 ≤ 1096; decide) x ⟨writes, within⟩)

private theorem result_limbs {s out : Cpu} {answer : Words}
    (result : Crypto.BlsFpMul.X86_64.NativeResult s out answer) :
    readLimbs out.mem (Crypto.BlsFpMul.X86_64.resultRegion s).base = answer := by
  have word (i : Fin 6) : out.mem.readSize .q ((Crypto.BlsFpMul.X86_64.resultRegion s).base +
      BitVec.ofNat 64 (8 * i.val)) = nthWord answer i.val := by
    rw [byteView_read64, result.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  have f := word 4
  have g := word 5
  cases answer
  simp [readLimbs, nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

theorem product_keeps_unwritable {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {events : List Event} (run : Crypto.BlsFpMul.X86_64.Replay base a s ops events t)
    (p : Val) (unwritable : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out i ops events data live _ form seen grants _ ih =>
    obtain ⟨effect, touch, mem, _⟩ :=
      Crypto.Kzg.FrMul.X86_64.memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have untouched : ¬effect.touches p := by
      intro used
      obtain ⟨access, present, writes, within⟩ := touch p used
      exact unwritable (by simpa [writes] using (grants.2 access present p within).2)
    exact ih.trans (by rw [mem]; exact effect.frame _ _ untouched)

set_option maxRecDepth 18000 in
theorem square_serial {base : Val} {c : Invocation base} {s : Cpu} (p : Powered c s)
    (code : Crypto.BlsFpMul.X86_64.loaded (multiplyAt base) (squareEntry base s)) :
    ∃ out events,
      Crypto.BlsFpMul.X86_64.Replay (multiplyAt base) (squareAuthority c s) (squareEntry base s)
        Crypto.BlsFpMul.X86_64.code events out ∧ Squared c s out := by
  let call := squareInvocation p code
  let out := execute Crypto.BlsFpMul.X86_64.code call.cpu
  have result := Crypto.BlsFpMul.X86_64.native_result call.cpu (multiplyAt base)
    call.inputs call.stackExtent call.resultExtent call.stackResult call.returnCanonical
  have site : call.cpu.rip = multiplyAt base + BitVec.ofNat 64 0 := by simpa using call.pc
  obtain ⟨events, paths⟩ := Crypto.BlsFpMul.X86_64.fragment_replay (ops := Crypto.BlsFpMul.X86_64.code)
    Crypto.BlsFpMul.X86_64.image_checked site call.code call.codeRights
    (Crypto.BlsFpMul.X86_64.call_grants call.inputs call.dataRights) result.live
  have noop (x : Val) (denied : ¬(Crypto.BlsFpMul.X86_64.callScope (multiplyAt base) call.cpu).exclusive x) :
      out.mem.read x = call.cpu.mem.read x :=
    product_keeps_unwritable paths x (fun h => denied (call.permissions.write x h))
  have computed := result.value
  have left := call.leftWord
  have right := call.rightWord
  unfold Crypto.BlsFpMul.X86_64.leftRegion at left
  unfold Crypto.BlsFpMul.X86_64.rightRegion at right
  dsimp only at left right
  rw [left, right, Crypto.BlsFpMul.X86_64.pack_words, Crypto.BlsFpMul.X86_64.pack_words] at computed
  change _ = Crypto.BlsFpMul.referenceValue
    (readLimbs (squareEntry base s).mem (Crypto.BlsFpMul.X86_64.leftRegion (squareEntry base s)).base).value
    (readLimbs (squareEntry base s).mem (Crypto.BlsFpMul.X86_64.rightRegion (squareEntry base s)).base).value at computed
  rw [(square_entry p).left, (square_entry p).right, candidate_before p, p.value] at computed
  have produced := result_limbs result
  change readLimbs out.mem (Crypto.BlsFpMul.X86_64.resultRegion (squareEntry base s)).base = _ at produced
  rw [square_result_region p] at produced
  have keptCandidate : readLimbs out.mem (candidateArea c.cpu).base = readLimbs s.mem (candidateArea c.cpu).base := by
    rw [← candidate_before p]
    refine limbs_kept _ _ _ (regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide))
      (by change 48 ≤ 48; decide) ?_
    intro x within
    apply noop
    rintro (output | scratch)
    · have apart := regionSlices_disjoint (frame c.cpu) 944 48 992 48 c.frame_valid
        (by decide) (by change 992 + 48 ≤ 1096; decide)
      have inside : (squareArea c.cpu).Contains x := square_result_region p ▸ output
      exact apart x ⟨within, inside⟩
    · have apart := regionSlices_disjoint (frame c.cpu) 880 56 944 48 c.frame_valid
        (by decide) (by change 944 + 48 ≤ 1096; decide)
      have inside : (mulScratch c.cpu).Contains x := square_scratch p ▸ scratch
      exact apart x ⟨inside, within⟩
  refine ⟨out, events, paths, ⟨result.live, result.returns.trans (square_return p), ?_,
    result.rbp.trans ((square_entry p).savedInput.trans p.savedInput),
    result.rbx.trans ((square_entry p).savedOutput.trans p.savedOutput), ?_, ?_, ?_, ?_⟩⟩
  · have sp : out.regs.get .rsp = (squareEntry base s).regs.get .rsp + 8#64 := result.stack
    rw [sp, (square_entry p).stack]
    bv_omega
  · rw [produced, computed]
    exact (Crypto.BlsFpPow.encoded_product _ _).symm
  · rw [keptCandidate]
    exact p.value
  · intro x inside
    have notProduct : ¬(Crypto.BlsFpMul.X86_64.callScope (multiplyAt base) call.cpu).exclusive x := by
      rintro (output | spill)
      · change (Crypto.BlsFpMul.X86_64.resultRegion (squareEntry base s)).Contains x at output
        rw [square_result_region p] at output
        exact regionSlices_disjoint (frame c.cpu) 992 48 1048 48 c.frame_valid
          (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨output, inside⟩
      · change (Crypto.BlsFpMul.X86_64.scratchRegion (squareEntry base s)).Contains x at spill
        rw [square_scratch p] at spill
        exact regionSlices_disjoint (frame c.cpu) 880 56 1048 48 c.frame_valid
          (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨spill, inside⟩
    have notLink : ¬(innerReturn c.cpu).Contains x := fun hit =>
      regionSlices_disjoint (frame c.cpu) 936 8 1048 48 c.frame_valid
        (by decide) (by change 1048 + 48 ≤ 1096; decide) x ⟨hit, inside⟩
    exact (noop x notProduct).trans ((square_entry_unchanged p x notLink).trans (p.saved x inside))
  · intro x away
    exact (noop x (fun touches => away (square_child_exclusive p x touches))).trans
      ((square_entry_unchanged p x (fun touches => away (inner_in_frame c touches))).trans (p.unchanged x away))

end Crypto.BlsFpSqrt.X86_64
