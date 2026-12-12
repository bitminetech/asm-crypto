import Proofs.BlsFp2MulFpStandard.X86ScalarSpec
import Proofs.BlsFpMul.X86StandardEqual

namespace Crypto.BlsFp2MulFpStandard.X86_64.BaselineChild

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event savedReg byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsFpMul.X86_64.StandardCall
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 40000
set_option maxHeartbeats 4500000

private def authority {base : Val} (c : Call false base) (s : Cpu) : Authority :=
  ⟨fun p => (clipped c).readable p ∧ (callScope (childBase false base) s).protected p,
   fun p => (clipped c).writable p ∧ ((childOut s).Contains p ∨ (childScratch s).Contains p),
   fun p => (clipped c).executable p ∧ (scalarRegion false base).Contains p⟩

def invocation {base : Val} {c : Call false base} {hi : Bool} {s : Cpu}
    (r : Ready c hi s) : Invocation (childBase false base) := by
  have a : leftRegion s = lane (left c.cpu) hi := by
    change (⟨s.regs.get .rdi, 48⟩ : Region) = ⟨(lane (left c.cpu) hi).base, 48⟩
    rw [r.a]
  have b : rightRegion s = right c.cpu := by
    change (⟨s.regs.get .rsi, 48⟩ : Region) = ⟨(right c.cpu).base, 48⟩
    rw [r.b]
  have out : resultRegion s = lane (dst c.cpu) hi := by
    change (⟨s.regs.get .rdx, 48⟩ : Region) = ⟨(lane (dst c.cpu) hi).base, 48⟩
    rw [r.out]
  have A (p : Val) (h : (leftRegion s).Contains p) : (left c.cpu).Contains p := lane_member rfl c.leftExtent (a ▸ h)
  have B (p : Val) (h : (rightRegion s).Contains p) : (right c.cpu).Contains p := b ▸ h
  have O (p : Val) (h : (resultRegion s).Contains p) : (dst c.cpu).Contains p := lane_member rfl c.dstExtent (out ▸ h)
  have scratchBase : (scratchRegion s).base = (frame c.cpu).base := by
    simp [scratchRegion, savedBase, r.stack, frame, BitVec.sub_sub]
  have scratch : scratchRegion s = regionSlice (frame c.cpu) 0 56 := by
    change (⟨(scratchRegion s).base, 56⟩ : Region) = ⟨(frame c.cpu).base + 0#64, 56⟩
    rw [scratchBase, BitVec.add_zero]
  have stack : stackRegion s = regionSlice (frame c.cpu) 0 64 := by
    change (⟨(scratchRegion s).base, 64⟩ : Region) = ⟨(frame c.cpu).base + 0#64, 64⟩
    rw [scratchBase, BitVec.add_zero]
  have link' : linkRegion s = regionSlice (frame c.cpu) 56 8 := by
    change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨(frame c.cpu).base + 56#64, 8⟩
    rw [r.stack]
    simp [frame]
    bv_omega
  have S (p : Val) (h : (scratchRegion s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ c.stackExtent (by change 0 + 56 ≤ 88; decide) p (scratch ▸ h)
  have L (p : Val) (h : (linkRegion s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ c.stackExtent (by change 56 + 8 ≤ 88; decide) p (link' ▸ h)
  have T (p : Val) (h : (stackRegion s).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ c.stackExtent (by change 0 + 64 ≤ 88; decide) p (stack ▸ h)
  have leftSep : (resultRegion s).Disjoint (leftRegion s) := fun p h => c.outputLeft p ⟨O p h.1, A p h.2⟩
  have rightSep : (resultRegion s).Disjoint (rightRegion s) := fun p h => c.outputRight p ⟨O p h.1, B p h.2⟩
  have aligned : (s.regs.get .rsp).toNat % 16 = 8 := by
    rw [r.stack, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide : 32 ≤ 88) c.stackNoWrap))]
    change ((c.cpu.regs.get .rsp).toNat - 32) % 16 = 8
    have := c.alignedSP
    have := c.stackNoWrap
    omega
  refine {
    cpu := s, authority := authority c s, pc := r.pc, live := r.live, code := r.code,
    stackAligned := aligned, leftAligned := ?_, rightAligned := ?_, resultAligned := ?_, poolAligned := c.alignedPool,
    codeExtent := c.scalarExtent, codeAccess := ?_, executableReadOnly := ?_,
    left := ⟨a.symm ▸ lane_valid rfl c.leftExtent hi, ?_⟩,
    right := ⟨b.symm ▸ c.rightExtent, ?_⟩, pool := ⟨c.poolExtent, ?_⟩,
    stackExtent := stack.symm ▸ regionSlice_valid _ _ _ c.stackExtent (by change 0 + 64 ≤ 88; decide),
    stackResult := fun p h => c.stackDst p ⟨T p h.1, O p h.2⟩,
    scratch := ⟨scratch.symm ▸ regionSlice_valid _ _ _ c.stackExtent (by change 0 + 56 ≤ 88; decide), ?_⟩,
    scratchWrite := ?_,
    scratchLeft := fun p h => c.stackLeft p ⟨S p h.1, A p h.2⟩,
    scratchRight := fun p h => c.stackRight p ⟨S p h.1, B p h.2⟩,
    scratchPool := fun p h => c.stackPool p ⟨S p h.1, h.2⟩,
    link := ⟨link'.symm ▸ regionSlice_valid _ _ _ c.stackExtent (by change 56 + 8 ≤ 88; decide), ?_⟩,
    resultExtent := out.symm ▸ lane_valid rfl c.dstExtent hi,
    resultWrite := ?_, permissions := ?_, returnCanonical := by rw [r.returnMatches]; exact r.returnCanonical,
    modulusImage := r.poolMatches, inverseImage := ?_,
    leftAlias := leftSep, rightAlias := rightSep, rightBound := ?_ }
  · rw [a]; exact lane_aligned c.alignedLeft hi
  · rw [b]; exact c.alignedRight
  · rw [out]; exact lane_aligned c.alignedOut hi
  · intro p hit
    exact ⟨(c.execScalar p hit).1, ⟨(c.execScalar p hit).2, .inr hit⟩, hit⟩
  · intro p h hw
    exact executable_read_only c p h.1 hw.1
  · intro p hit
    have g := c.readLeft p (A p hit)
    exact ⟨g.1, ⟨g.2, .inl (.inr (.inr (.inr (.inl (A p hit)))))⟩,
      .inl (.inr (.inr (.inr ⟨.inl hit, fun other => leftSep p ⟨other, hit⟩⟩)))⟩
  · intro p hit
    have g := c.readRight p (B p hit)
    exact ⟨g.1, ⟨g.2, .inl (.inr (.inr (.inr (.inr (.inl (B p hit))))))⟩,
      .inl (.inr (.inr (.inr ⟨.inr hit, fun other => rightSep p ⟨other, hit⟩⟩)))⟩
  · intro p hit
    have g := c.readPool p hit
    exact ⟨g.1, ⟨g.2, .inl (.inr (.inr (.inl hit)))⟩, .inl (.inr (.inl hit))⟩
  · intro p hit
    have g := c.readFrame p (S p hit)
    exact ⟨g.1, ⟨g.2, .inr (.inl (S p hit))⟩, .inr (.inr hit)⟩
  · intro p hit
    have g := c.writeFrame p (S p hit)
    exact ⟨g.1, ⟨g.2, .inl (S p hit)⟩, .inr hit⟩
  · intro p hit
    have g := c.readFrame p (L p hit)
    exact ⟨g.1, ⟨g.2, .inr (.inl (L p hit))⟩, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have g := c.writeOut p (O p hit)
    exact ⟨g.1, ⟨g.2, .inr (O p hit)⟩, .inl hit⟩
  · exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
  · change s.mem.readSize .q (childBase false base + BitVec.ofNat 64
        (Crypto.BlsFpMul.Standard.x86ModulusOffset + 48)) = _
    have h := r.inverseMatches
    change s.mem.readSize .q ((childBase false base + BitVec.ofNat 64
        Crypto.BlsFpMul.Standard.x86ModulusOffset) + 48#64) = _ at h
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact h
  · rw [b]
    change (memoryWords s (right c.cpu).base).value < _
    rw [r.valueB]
    exact c.canonicalRight

def run (s : Cpu) := execute stagedCode s

def trace (s : Cpu) := observe stagedCode s

open private output_read returned_regs from Proofs.BlsFpMul.X86StandardEqual in
theorem child {base : Val} {c : Call false base} {hi : Bool} {s : Cpu}
    (ready : Ready c hi s) :
    LinkedReplay (family false base) (clipped c) s (trace s) (run s) ∧ ScalarEffects ready (run s) ∧
    ∀ p, ¬ (childScratch s).Contains p → ¬ (childOut s).Contains p →
      (run s).mem.read p = s.mem.read p := by
  let call := invocation ready
  have proof := native_result s (childBase false base) call.inputs call.stackExtent
    call.resultExtent call.stackResult call.returnCanonical
  have atStart : s.rip = childBase false base + BitVec.ofNat 64 0 := by simpa using ready.pc
  obtain ⟨events, path⟩ := fragment_replay (ops := stagedCode) image_checked atStart call.code
    call.codeRights (call_grants call.inputs call.dataRights) proof.live
  have replay := mul_family (base := base) path
  rw [path.observes] at replay
  have value := proof.value
  have a := call.leftWord
  have b := call.rightWord
  change wordsAt (afterSave s).mem (s.regs.get .rdi) = wordsAt s.mem (s.regs.get .rdi) at a
  change wordsAt (afterSave s).mem (s.regs.get .rsi) = wordsAt s.mem (s.regs.get .rsi) at b
  rw [a, b, pack_words, pack_words] at value
  have output := output_read call (KeepsBorrowed.refl _ _) proof
  have frame (p : Val) (hs : ¬ (childScratch s).Contains p) (ho : ¬ (childOut s).Contains p) :
      (run s).mem.read p = s.mem.read p := by
    have farOut := caller_outside_delta _ call.resultExtent p ho
    have farStack := caller_outside_delta _ call.scratch.extent p hs
    have cell : (byteView (run s).mem).cells p = (byteView s.mem).cells p := by
      change (byteView (execute stagedCode s).mem).cells p = _
      rw [proof.memory]
      exact (writeWords_outside _ _ _ _ _ farOut).trans (pushed_byte s p farStack)
    simpa only [byteView_read] using read8_of_cell p cell
  refine ⟨weaken replay ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩, ⟨proof.live,
    proof.returns.trans ready.returnMatches, ?_, proof.status, returned_regs proof, ?_, frame⟩, frame⟩
  · rw [run, proof.stack, ready.stack]
    bv_omega
  · change memoryWords (run s) (s.regs.get .rdx) = _ at output
    rw [ready.out] at output
    change _ = referenceValue (memoryWords s (s.regs.get .rdi)).value
      (memoryWords s (s.regs.get .rsi)).value at value
    rw [ready.a, ready.b, ready.valueA, ready.valueB] at value
    rw [output]
    exact value

theorem trace_agrees {base : Val} {c d : Call false base} {hi : Bool} {s t : Cpu}
    (p : Ready c hi s) (q : Ready d hi t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (a : s.regs.get .rdi = t.regs.get .rdi)
    (b : s.regs.get .rsi = t.regs.get .rsi) (out : s.regs.get .rdx = t.regs.get .rdx) :
    trace s = trace t :=
  public_trace (invocation p).inputs (invocation q).inputs ⟨sp, out, a, b⟩

end Crypto.BlsFp2MulFpStandard.X86_64.BaselineChild
