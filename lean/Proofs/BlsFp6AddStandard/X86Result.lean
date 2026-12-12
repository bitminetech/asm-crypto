import Proofs.BlsFp6AddStandard.X86Run
import Proofs.BlsFp6AddStandard.EthLibAdapter

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp6Add (Coefficients)
open Crypto.BlsFp2AddStandard.X86_64 (returned resultWords coefficientValues words_same)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def coefficients (s : Cpu) (r : Region) : Coefficients :=
  ⟨⟨memoryWords s (coefficient r 0 false).base, memoryWords s (coefficient r 0 true).base⟩,
    ⟨memoryWords s (coefficient r 1 false).base, memoryWords s (coefficient r 1 true).base⟩,
    ⟨memoryWords s (coefficient r 2 false).base, memoryWords s (coefficient r 2 true).base⟩⟩

theorem lanes_disjoint {r : Region} (valid : r.Valid) (length : r.bytes = 288)
    {i j : Fin 3} (different : i ≠ j) : (lane r i).Disjoint (lane r j) := by
  have ne : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  have fits (k : Fin 3) : offset k + 96 ≤ r.bytes := by
    have := k.isLt
    rw [length]
    unfold offset
    omega
  have order : offset i + 96 ≤ offset j ∨ offset j + 96 ≤ offset i := by
    unfold offset
    omega
  intro p both
  exact order.elim (fun before => regionSlices_disjoint r _ _ _ _ valid before (fits j) p both)
    (fun after => regionSlices_disjoint r _ _ _ _ valid after (fits i) p ⟨both.2,both.1⟩)

theorem invoke_memory {sha : Bool} {base : Val} {c : Call sha base} {i s}
    (placed : Positioned c i s) {p : Val} (outside : ¬ (Crypto.HMACSHA256.regionSlice (frame c.cpu) 32 8).Contains p) :
    (invoked sha base i s).mem.read p = s.mem.read p := by
  have slot : s.regs.get .rsp - 8#64 = (frame c.cpu).base + BitVec.ofNat 64 32 := by
    rw [placed.sp]; simp [frame, BitVec.sub_sub]; bv_omega
  change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base i)).read p = _
  have away (j : Nat) (fit : j < 8) : p ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
    intro eq
    apply outside
    rw [eq, slot]
    exact caller_region_contains_offset _
      (Crypto.HMACSHA256.regionSlice_valid _ 32 8 c.stackExtent (by change 40 ≤ 64; decide)) _ fit
  apply Crypto.HMACSHA256.X86_64.store64_outside
  by_contra! fit
  exact away _ fit (by rw [BitVec.ofNat_toNat]; bv_omega)

theorem stage_keeps_other {sha : Bool} {base : Val} {c : Call sha base} {i j s}
    (stage : Stage c i s) (ready : Ready c i s) (different : j ≠ i) {p : Val}
    (hit : (lane (dst c.cpu) j).Contains p) : stage.out.mem.read p = s.mem.read p :=
  stage.unchanged (fun work => c.stackDst p ⟨frame_inside ready work, lane_member rfl c.dstExtent hit⟩)
    (fun result => lanes_disjoint c.dstExtent rfl different p ⟨hit, ready.out ▸ result⟩)

theorem Stage.input_words {sha : Bool} {base : Val} {c : Call sha base} {i s events}
    (stage : Stage c i s) (prior : LinkedReplay (family sha base) (clipped c) c.cpu events s)
    (ready : Ready c i s) (input : stage.input = child_call prior ready) :
    resultWords stage.input.cpu (Crypto.BlsFp2AddStandard.X86_64.left stage.input.cpu) =
      resultWords c.cpu (lane (left c.cpu) i) ∧
    resultWords stage.input.cpu (Crypto.BlsFp2AddStandard.X86_64.right stage.input.cpu) =
      resultWords c.cpu (lane (right c.cpu) i) := by
  rw [stage.placed, ready.a, ready.b]
  have same (r : Region) (valid : r.Valid) (length : r.bytes = 288)
      (stack : (frame c.cpu).Disjoint r) (out : (dst c.cpu).Disjoint r) (hi : Bool) :
      memoryWords s (coefficient r i hi).base = memoryWords c.cpu (coefficient r i hi).base := by
    apply words_same _ _ _ rfl
      (Crypto.BlsFp2AddStandard.X86_64.lane_valid rfl (lane_valid length valid i) hi)
    intro p hit
    exact inputs_held prior stack out (lane_member length valid
      (Crypto.BlsFp2AddStandard.X86_64.lane_member rfl (lane_valid length valid i) hit))
  unfold resultWords
  change _ = _ ∧ _ = _
  simp only [coefficient] at same
  rw [same (left c.cpu) c.leftExtent rfl c.stackLeft c.outputLeft false,
    same (left c.cpu) c.leftExtent rfl c.stackLeft c.outputLeft true,
    same (right c.cpu) c.rightExtent rfl c.stackRight c.outputRight false,
    same (right c.cpu) c.rightExtent rfl c.stackRight c.outputRight true]
  exact ⟨rfl, rfl⟩

theorem Stage.value {sha : Bool} {base : Val} {c : Call sha base} {i s events}
    (stage : Stage c i s) (prior : LinkedReplay (family sha base) (clipped c) c.cpu events s)
    (ready : Ready c i s) (input : stage.input = child_call prior ready) :
    coefficientValues stage.out (lane (dst c.cpu) i) =
      Crypto.BlsFp2AddStandard.ethlibReference (resultWords c.cpu (lane (left c.cpu) i))
        (resultWords c.cpu (lane (right c.cpu) i)) := by
  have values := stage.result.value
  have words := stage.input_words prior ready input
  rwa [words.1, words.2, stage.placed, ready.out] at values

end Crypto.BlsFp6AddStandard.X86_64
