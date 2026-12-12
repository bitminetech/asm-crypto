import Proofs.Ed25519Sign.X86RootReduction

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_read Event)
open Crypto.Ed25519.ScalarReduce.X86_64 (blockAt blockAt_words)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Keccak256 (byteLength)

def signatureBlock (initial s : Cpu) (atByte : Nat) :=
  blockAt s.mem (initial.regs.get .rdx + BitVec.ofNat 64 atByte)

abbrev firstHalf (s : Cpu) := regionSlice (signatureRegion s) 0 32

structure Copied (initial s : Cpu) (base : Val) (r : Vector UInt8 32) : Prop where
  cursor : Cursor base initial s 350
  status : s.regs.get .rax = 0#64
  first : signatureBlock initial s 0 = r

theorem RootInput.imageAfter {profile base scope initial s events}
    (a : RootInput profile base scope initial) (front : Replay scope initial events s) :
    Crypto.X86_64.FieldReplay.loaded image base s := by
  intro j within
  have p : (rootText base).Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset _ a.rootValid j within
  change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 j)) = _
  rw [front.frame _ (a.sharedStable _ (a.rootOwned _ p))]
  exact a.rootImage j within

theorem Cursor.runCopy {profile base scope initial s events}
    (a : RootInput profile base scope initial) (c : Cursor base initial s 309)
    (front : Replay scope initial events s) :
    Replay scope s (copyEvents (base + 309#64) (initial.regs.get .rsp - 536#64 + 64#64)
      (initial.regs.get .rdx)) (copiedR s) ∧
    Copied initial (copiedR s) base (localBlock s 64) ∧
    (∀ p, ¬(firstHalf initial).Contains p → (copiedR s).mem.read p = s.mem.read p) := by
  let e := a.toEntryInput
  have source (j : Nat) (inside : j < 32) :
      (frame initial).Contains (sourceR s + BitVec.ofNat 64 j) := by
    unfold sourceR
    exact e.framePart 1240 32 (by decide) _ (c.inBlock e 64 (by decide) ⟨j, inside⟩)
  have firstValid := regionSlice_valid (signatureRegion initial) 0 32 a.signature.extent (by change 32 ≤ 64; decide)
  have firstBase : (firstHalf initial).base = initial.regs.get .rdx := by
    simp [regionSlice, signatureRegion]
  have inFirst (j : Nat) (inside : j < 32) :
      (firstHalf initial).Contains (s.regs.get .rbp + BitVec.ofNat 64 j) := by
    rw [c.signature, ← firstBase]
    exact caller_region_contains_offset _ firstValid j inside
  have separate (i : Fin 4) (j : Fin 8) :
      32 ≤ (sourceR s + BitVec.ofNat 64 (8 * (i : Nat)) + BitVec.ofNat 64 (j : Nat) - s.regs.get .rbp).toNat := by
    rw [c.signature, ← firstBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_outside_delta _ firstValid
    intro hit
    exact a.signature.apart _
      ⟨regionSlice_inside _ _ _ a.signature.extent (by change 32 ≤ 64; decide) _ hit,
        source (8 * (i : Nat) + (j : Nat)) (by have hi := i.isLt; have hj := j.isLt; omega)⟩
  have path := copyR_replay c.pc c.live (a.imageAfter front) e.textAuthority e.localScoped e.ownsText
    (fun j inside => by
      have p := source j inside
      have owns := e.frameOwned _ p
      exact ⟨e.canonical _ (.inr owns), .inr owns, e.readFrame _ p⟩)
    (fun j inside => by
      have p := regionSlice_inside _ _ _ a.signature.extent (by change 32 ≤ 64; decide) _ (inFirst j inside)
      have owns := a.signature.owns _ p
      exact ⟨e.canonical _ (.inr owns), owns, a.signature.write _ p⟩) separate
  obtain ⟨live, pc, status, regs, mem⟩ := copiedR_effect s c.live separate
  have frame (p : Val) (outside : ¬(firstHalf initial).Contains p) :
      (copiedR s).mem.read p = s.mem.read p := by
    have gap : 32 ≤ (p - s.regs.get .rbp).toNat := by
      rw [c.signature, ← firstBase]
      exact caller_outside_delta _ firstValid p outside
    rw [← byteView_read, mem]
    unfold Arm64.Memory.read8
    rw [writeWords_outside (byteView s.mem) _ (wordR s) 4 _ gap]
    exact byteView_read s.mem p
  have next : Cursor base initial (copiedR s) 350 := by
    refine ⟨?_, live, (regs .rsp (by decide)).trans c.stack,
      (regs .rbx (by decide)).trans c.message, (regs .rbp (by decide)).trans c.signature,
      (regs .r12 (by decide)).trans c.modulus, ?_⟩
    · rw [pc, c.pc, BitVec.add_assoc]; rfl
    · intro p saved
      refine (frame p ?_).trans (c.saved p saved)
      intro hit
      exact a.signature.apart _ ⟨regionSlice_inside _ _ _ a.signature.extent (by change 32 ≤ 64; decide) _ hit,
        e.framePart 1664 48 (by decide) _ saved⟩
  have resultWord (i : Nat) (bound : i < 4) :
      (copiedR s).mem.readSize .q (initial.regs.get .rdx + BitVec.ofNat 64 (8 * i)) =
        s.mem.readSize .q (sourceR s + BitVec.ofNat 64 (8 * i)) := by
    rw [← c.signature, byteView_read64, mem, writeWords_word _ _ _ 4 i bound (by decide)]
    rfl
  refine ⟨?_, ⟨next, status, ?_⟩, frame⟩
  · simpa only [c.pc, sourceR, c.stack, c.signature] using path
  · unfold signatureBlock localBlock
    rw [blockAt_words, blockAt_words]
    apply congrArg (fun words : Crypto.P256.ModAdd.Words => EthLib.Base.ByteOrder.toLE 32 words.value)
    simp only [Crypto.P256.ModMul.X86_64.readLimbs, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [show s.regs.get .rsp + BitVec.ofNat 64 64 = sourceR s from rfl]
    have w0 := resultWord 0 (by decide)
    have w1 := resultWord 1 (by decide)
    have w2 := resultWord 2 (by decide)
    have w3 := resultWord 3 (by decide)
    simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    rw [w0, w1, w2, w3]

#print axioms Cursor.runCopy

end Crypto.Ed25519.Sign.X86_64
