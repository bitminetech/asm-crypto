import Proofs.BlsFp12MulStandard.X86Return
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 platformState savedReg)
open Crypto.AES128CTR.X86_64 (observations observations_length)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Inverse.X86_64 (ReturnWords limbs_view)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_outside frame_saved_word)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6Mul (reduced coefficients)

structure Public (s t : Cpu) : Prop where
  input : s.regs.get .rdi = t.regs.get .rdi
  other : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem Public.layout {s t : Cpu} (p : Public s t) : layout s = layout t := by
  unfold X86_64.layout frame
  rw [p.input, p.other, p.output, p.stack]

def spillRegion (s : Cpu) := regionSlice (frame s) 2872 48

private theorem saved_region_valid {base : Val} (c : Invocation base) : (spillRegion c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 2872 + 48 ≤ 2920; decide)

theorem saved_region_inside {base : Val} (c : Invocation base) (p : Val)
    (holds : (spillRegion c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 2872 + 48 ≤ 2920; decide) p holds

private theorem save_base (s : Cpu) : (spillRegion s).base = savedBase s := by
  have eq (sp : Val) : sp - 2920#64 + 2872#64 = sp - 48#64 := by bv_omega
  exact eq (s.regs.get .rsp)

theorem captured_outside {base : Val} (c : Invocation base) (cap : Captured c.cpu (captureState c.cpu))
    (p : Val) (outside : ¬(spillRegion c.cpu).Contains p) :
    (byteView (captureState c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  rw [cap.mem]
  apply congrArg (fun value => some (none, value))
  rw [← frame_saved_memory .entry]
  apply frame_saved_outside
  rw [← save_base]
  exact caller_outside_delta _ (saved_region_valid c) p outside

theorem saved_words {base : Val} (c : Invocation base) {s : Cpu}
    (head : Captured c.cpu (captureState c.cpu))
    (outside : ∀ p, ¬(layout c.cpu).child.Contains p → ¬((layout c.cpu).region .scratch).Contains p →
      ¬((layout c.cpu).region .sums).Contains p →
      ¬(outputArea c.cpu).Contains p → (byteView s.mem).cells p = (byteView (captureState c.cpu).mem).cells p) :
    ReturnWords c.cpu s := by
  have keep (p : Val) (hit : (spillRegion c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p := by
    have noChild : ¬(layout c.cpu).child.Contains p := by
      intro overlap
      rw [child_slice] at overlap
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 2872 + 48 ≤ 2920; decide) p ⟨overlap, hit⟩
    have noWork : ¬((layout c.cpu).region .scratch).Contains p := by
      intro overlap
      rw [work_slice] at overlap
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 2872 + 48 ≤ 2920; decide) p ⟨overlap, hit⟩

    have noSums : ¬((layout c.cpu).region .sums).Contains p := by
      intro overlap
      rw [sums_slice] at overlap
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 2872 + 48 ≤ 2920; decide) p ⟨overlap, hit⟩
    rw [← head.mem]
    exact outside p noChild noWork noSums (fun overlap => c.outputStack p ⟨overlap, saved_region_inside c p hit⟩)
  refine ⟨?_, ?_⟩
  · rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have src := caller_region_contains_offset (incoming c.cpu) c.incomingValid j.val j.isLt
    have away : ¬(frame c.cpu).Contains (c.cpu.regs.get .rsp + BitVec.ofNat 64 j.val) :=
      fun writable => c.separated _ (.inr writable) (.inr (.inr (.inl src)))
    exact (outside _ (fun h => away (child_inside c _ h)) (fun h => away (work_inside c _ h))
      (fun h => away (sums_inside c _ h))
      (fun h => c.separated _ (.inl h) (.inr (.inr (.inl src))))).trans
      (captured_outside c head _ (fun h => away (saved_region_inside c _ h)))
  · intro k
    have addr : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - k.val)) =
        savedBase c.cpu + BitVec.ofNat 64 (savedOffset k) := rfl
    rw [addr]
    have stable : s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) =
        (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      rw [← save_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply keep
      apply caller_region_contains_offset _ (saved_region_valid c)
      change 8 * (5 - k.val) + j.val < 48
      have := k.isLt
      have := j.isLt
      omega
    rw [stable, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu k

end Crypto.BlsFp12MulStandard.X86_64
