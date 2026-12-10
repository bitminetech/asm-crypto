import Proofs.BlsG1Neg.X86ActualCallee
import Proofs.BlsG1Neg.X86CopyMemory
import Proofs.BlsG1Neg.WordOutput

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copiedMemory copied_words_memory)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

theorem copied_word (m : Mem) (src dst : Val) (i : Nat) (index : i < 6)
    (srcValid : (copyRegion src 6).Valid) (dstValid : (copyRegion dst 6).Valid)
    (separate : (copyRegion src 6).Disjoint (copyRegion dst 6)) :
    (Crypto.BlsG1Neg.X86_64.copiedMemory 6 m src dst).readSize .q (dst + BitVec.ofNat 64 (8 * i)) =
      m.readSize .q (src + BitVec.ofNat 64 (8 * i)) := by
  rw [byteView_read64, Crypto.BlsG1Neg.X86_64.copied_words_memory 6 m src dst srcValid dstValid separate,
    writeWords_word _ _ _ 6 i index (by decide), ← byteView_read64]

theorem copied_words (s : Cpu) (src dst : Val)
    (srcValid : (copyRegion src 6).Valid) (dstValid : (copyRegion dst 6).Valid)
    (separate : (copyRegion src 6).Disjoint (copyRegion dst 6)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords
      {s with mem := Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst} dst =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s src := by
  have h (i : Fin 6) := copied_word s.mem src dst i.val i.isLt srcValid dstValid separate
  have zero := h 0
  change (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 0#64) =
    s.mem.readSize .q (src + 0#64) at zero
  rw [BitVec.add_zero, BitVec.add_zero] at zero
  unfold Crypto.BlsFpNeg.X86_64.Standard.memoryWords
  simp only
  rw [zero, show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 8) = s.mem.readSize .q (src + 8) from h 1,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 16) = s.mem.readSize .q (src + 16) from h 2,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 24) = s.mem.readSize .q (src + 24) from h 3,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 32) = s.mem.readSize .q (src + 32) from h 4,
    show (Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst).readSize .q (dst + 40) = s.mem.readSize .q (src + 40) from h 5]

theorem copied_preserves_words (s : Cpu) (source src dst : Val)
    (sourceValid : (copyRegion source 6).Valid)
    (srcValid : (copyRegion src 6).Valid) (dstValid : (copyRegion dst 6).Valid)
    (separate : (copyRegion src 6).Disjoint (copyRegion dst 6))
    (sourceSeparate : (copyRegion source 6).Disjoint (copyRegion dst 6)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords
      {s with mem := Crypto.BlsG1Neg.X86_64.copiedMemory 6 s.mem src dst} source =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s source := by
  have view := Crypto.BlsG1Neg.X86_64.copied_words_memory 6 s.mem src dst srcValid dstValid separate
  have same := Crypto.BlsG1Neg.separate_words (m := byteView s.mem) (src := source) (dst := dst)
    (fun i => (byteView s.mem).read64 (src + BitVec.ofNat 64 (8 * i))) sourceValid dstValid sourceSeparate
  rw [← view] at same
  simpa [Crypto.BlsFpNeg.X86_64.Standard.memoryWords, Crypto.BlsFpNeg.ARM64.readWords,
    ← byteView_read64] using same

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prepared_y (s : Cpu) (live : s.ms = none)
    (xSrcValid : (copyRegion (s.regs.get .rdi) 6).Valid)
    (xDstValid : (copyRegion (s.regs.get .rsi) 6).Valid)
    (zSrcValid : (copyRegion (s.regs.get .rdi + 96#64) 6).Valid)
    (zDstValid : (copyRegion (s.regs.get .rsi + 96#64) 6).Valid)
    (yValid : (copyRegion (s.regs.get .rdi + 48#64) 6).Valid)
    (stackValid : (copyRegion (s.regs.get .rsp - 104#64) 6).Valid)
    (xDisjoint : (copyRegion (s.regs.get .rdi) 6).Disjoint (copyRegion (s.regs.get .rsi) 6))
    (zDisjoint : (copyRegion (s.regs.get .rdi + 96#64) 6).Disjoint (copyRegion (s.regs.get .rsi + 96#64) 6))
    (yStack : (copyRegion (s.regs.get .rdi + 48#64) 6).Disjoint (copyRegion (s.regs.get .rsp - 104#64) 6))
    (yX : (copyRegion (s.regs.get .rdi + 48#64) 6).Disjoint (copyRegion (s.regs.get .rsi) 6))
    (yZ : (copyRegion (s.regs.get .rdi + 48#64) 6).Disjoint (copyRegion (s.regs.get .rsi + 96#64) 6))
    (pushedPreserves : Crypto.BlsFpNeg.X86_64.Standard.memoryWords (pushed s) (s.regs.get .rdi + 48#64) =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s (s.regs.get .rdi + 48#64)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords (prepared s) (s.regs.get .rsp - 104#64) =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s (s.regs.get .rdi + 48#64) := by
  let m0 := (pushed s).mem
  let m1 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m0 (s.regs.get .rdi) (s.regs.get .rsi)
  let m2 := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m1 (s.regs.get .rdi + 96#64) (s.regs.get .rsi + 96#64)
  let y := s.regs.get .rdi + 48#64
  let stack := s.regs.get .rsp - 104#64
  have stage : Crypto.BlsFpNeg.X86_64.Standard.memoryWords
      {s with mem := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m2 y stack} stack =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords {s with mem := m2} y :=
    copied_words {s with mem := m2} y stack yValid stackValid yStack
  have keepZ : Crypto.BlsFpNeg.X86_64.Standard.memoryWords {s with mem := m2} y =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords {s with mem := m1} y :=
    copied_preserves_words {s with mem := m1} y (s.regs.get .rdi + 96#64)
      (s.regs.get .rsi + 96#64) yValid zSrcValid zDstValid zDisjoint yZ
  have keepX : Crypto.BlsFpNeg.X86_64.Standard.memoryWords {s with mem := m1} y =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords {s with mem := m0} y :=
    copied_preserves_words {s with mem := m0} y (s.regs.get .rdi) (s.regs.get .rsi)
      yValid xSrcValid xDstValid xDisjoint yX
  have memory := prefix_memory s live
  have read := congrArg (fun m => Crypto.BlsFpNeg.X86_64.Standard.memoryWords {s with mem := m} stack) memory
  have first : Crypto.BlsFpNeg.X86_64.Standard.memoryWords (prepared s) stack =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords
        {s with mem := Crypto.BlsG1Neg.X86_64.copiedMemory 6 m2 y stack} stack := by
    simpa only [Crypto.BlsFpNeg.X86_64.Standard.memoryWords, m0, m1, m2, y, stack, BitVec.add_zero] using read
  exact first.trans (stage.trans (keepZ.trans (keepX.trans pushedPreserves)))

theorem push_preserves_words (s : Cpu) (source : Val)
    (sourceValid : (copyRegion source 6).Valid)
    (savedValid : (copyRegion (Crypto.HMACSHA256.X86_64.savedBase s) 6).Valid)
    (disjoint : (copyRegion source 6).Disjoint (copyRegion (Crypto.HMACSHA256.X86_64.savedBase s) 6)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords (pushed s) source =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s source := by
  have view (t : Cpu) : Crypto.BlsFpNeg.X86_64.Standard.memoryWords t source =
      Crypto.BlsFpNeg.ARM64.readWords (byteView t.mem) source := by
    simp only [Crypto.BlsFpNeg.X86_64.Standard.memoryWords, Crypto.BlsFpNeg.ARM64.readWords, byteView_read64]
  rw [view, view]
  apply Crypto.BlsG1Neg.ARM64.words_from_cells sourceValid
  intro p inside
  have outside := Crypto.ARM64.Imported.caller_outside_delta _ savedValid p
    (fun hit => disjoint p ⟨inside, hit⟩)
  have eq : (pushed s).mem.read p = s.mem.read p := by
    exact Crypto.HMACSHA256.X86_64.frame_saved_outside .key s p outside
  simp [byteView, Arm64.Memory.ofFn, eq]

theorem write_link_preserves_words (s : Cpu) (source slot value : Val)
    (sourceValid : (copyRegion source 6).Valid)
    (slotValid : (⟨slot, 8⟩ : Region).Valid)
    (disjoint : (copyRegion source 6).Disjoint (⟨slot, 8⟩ : Region)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords {s with mem := s.mem.writeSize .q slot value} source =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s source := by
  have view (t : Cpu) : Crypto.BlsFpNeg.X86_64.Standard.memoryWords t source =
      Crypto.BlsFpNeg.ARM64.readWords (byteView t.mem) source := by
    simp only [Crypto.BlsFpNeg.X86_64.Standard.memoryWords, Crypto.BlsFpNeg.ARM64.readWords, byteView_read64]
  rw [view, view, Crypto.X86_64.byteView_write64]
  apply Crypto.BlsG1Neg.ARM64.words_from_cells sourceValid
  intro p inside
  have outside := Crypto.ARM64.Imported.caller_outside_delta _ slotValid p
    (fun hit => disjoint p ⟨inside, hit⟩)
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem called_y (accelerated : Bool) (base : Val) (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (base + BitVec.ofInt 64 (childDelta accelerated)) = true)
    (stackValid : (copyRegion (s.regs.get .rsp - 104#64) 6).Valid)
    (linkValid : (⟨s.regs.get .rsp - 112#64, 8⟩ : Region).Valid)
    (disjoint : (copyRegion (s.regs.get .rsp - 104#64) 6).Disjoint
      (⟨s.regs.get .rsp - 112#64, 8⟩ : Region))
    (preparedCorrect : Crypto.BlsFpNeg.X86_64.Standard.memoryWords (prepared s) (s.regs.get .rsp - 104#64) =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s (s.regs.get .rdi + 48#64)) :
    Crypto.BlsFpNeg.X86_64.Standard.memoryWords (called accelerated s) (s.regs.get .rsp - 104#64) =
      Crypto.BlsFpNeg.X86_64.Standard.memoryWords s (s.regs.get .rdi + 48#64) := by
  have pre := prefix_public s live
  have preserve := write_link_preserves_words (prepared s) (s.regs.get .rsp - 104#64)
    (s.regs.get .rsp - 112#64) (base + 308#64) stackValid linkValid disjoint
  have slot : (prepared s).regs.get .rsp - 8#64 = s.regs.get .rsp - 112#64 := by
    rw [pre.2.2.1, BitVec.sub_sub]
    rfl
  rw [call_effect accelerated base s pc live target, slot]
  exact preserve.trans preparedCorrect

#print axioms called_y
#print axioms write_link_preserves_words
#print axioms push_preserves_words
#print axioms prepared_y
#print axioms copied_preserves_words
#print axioms copied_words
#print axioms copied_word
end Crypto.BlsG1Neg.X86Profiles
