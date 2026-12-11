import Proofs.KzgFrToBytes.X86Child

namespace Crypto.Kzg.FrToBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Kzg.FrCanonical.X86_64 (word_separate)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView_read64 read64_write64)

def encodePrefix (count : Nat) : List Instr := (List.range count).flatMap encodeLimb
def encoded (s : Cpu) : Cpu := execute encodeCode s

private def dest (i : Nat) : Nat := 8 * (3 - i)

private def storeLimb (s : Cpu) (i : Nat) (m : Mem) : Mem :=
  m.writeSize .q (s.regs.get .rbx + BitVec.ofNat 64 (dest i))
    (Arm64.rev64 (s.mem.readSize .q (sourceAddress s i)))

private def stored (s : Cpu) : Nat → Mem
  | 0 => s.mem
  | i + 1 => storeLimb s i (stored s i)

structure EncodingInput (s : Cpu) : Prop where
  srcValid : (Region.mk (s.regs.get .rsp) 32).Valid
  dstValid : (Region.mk (s.regs.get .rbx) 32).Valid
  apart : (Region.mk (s.regs.get .rsp) 32).Disjoint ⟨s.regs.get .rbx, 32⟩
  live : s.ms = none

private theorem store_outside (s : Cpu) (input : EncodingInput s) (i : Nat) (m : Mem) (p : Val)
    (other : ¬(Region.mk (s.regs.get .rbx) 32).Contains p) : (storeLimb s i m).read p = m.read p := by
  apply store64_outside
  exact Crypto.Kzg.FrCanonical.X86_64.outside_offset _ _ 32 (dest i) 8
    (by unfold dest; omega) (caller_outside_delta _ input.dstValid _ other)

private theorem stored_outside (s : Cpu) (input : EncodingInput s) (n : Nat) (p : Val)
    (other : ¬(Region.mk (s.regs.get .rbx) 32).Contains p) : (stored s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih => exact (store_outside s input n _ p other).trans ih

private theorem source_preserved (s : Cpu) (input : EncodingInput s) (n i : Nat) (limit : i < 4) :
    (stored s n).readSize .q (sourceAddress s i) = s.mem.readSize .q (sourceAddress s i) := by
  apply Mem.readN_congr _ _ _ 8
  intro j byte
  apply stored_outside s input n _
  intro output
  apply input.apart _ ⟨?_, output⟩
  rw [sourceAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ input.srcValid _ (by change 8 * i + j < 32; omega)

private structure PrefixFacts (s out : Cpu) (count : Nat) : Prop where
  memory : out.mem = stored s count
  stack : out.regs.get .rsp = s.regs.get .rsp
  output : out.regs.get .rbx = s.regs.get .rbx
  live : out.ms = s.ms
  statusRegister : out.regs.get .rax = s.regs.get .rax

set_option maxRecDepth 12000 in
private theorem prefix_facts (s : Cpu) (input : EncodingInput s) (n : Nat) (limit : n ≤ 4) :
    PrefixFacts s (execute (encodePrefix n) s) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let before := execute (encodePrefix n) s
    have prev : PrefixFacts s before n := ih (by omega)
    have split : execute (encodePrefix (n + 1)) s = execute (encodeLimb n) before := by
      simp only [encodePrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, execute_append, before]
    have word : before.mem.readSize .q (sourceAddress before n) = s.mem.readSize .q (sourceAddress s n) := by
      rw [show sourceAddress before n = sourceAddress s n by unfold sourceAddress; rw [prev.stack],
        prev.memory, source_preserved s input n n (by omega)]
    have written : outputAddress before n = s.regs.get .rbx + BitVec.ofNat 64 (dest n) := by
      unfold outputAddress dest
      rw [prev.output]
    have running := prev.live.trans input.live
    rw [split]
    refine ⟨?_, (encode_limb_rsp _ _ running).trans prev.stack,
      (encode_limb_rbx _ _ running).trans prev.output, ?_, ?_⟩
    · rw [encode_limb_memory _ _ running, written, word, prev.memory]
      rfl
    · rw [encode_limb_effect _ _ running]
      exact prev.live
    · rw [encode_limb_effect _ _ running]
      simpa [encodedLimb, Regs.get_set_ne] using prev.statusRegister

structure EncodingFacts (s : Cpu) : Prop where
  words : readLimbs (encoded s).mem (s.regs.get .rbx) =
    reverseWords (readLimbs s.mem (s.regs.get .rsp))
  stack : (encoded s).regs.get .rsp = s.regs.get .rsp
  output : (encoded s).regs.get .rbx = s.regs.get .rbx
  live : (encoded s).ms = s.ms
  statusRegister : (encoded s).regs.get .rax = s.regs.get .rax
  frame : ∀ p, ¬(Region.mk (s.regs.get .rbx) 32).Contains p → (encoded s).mem.read p = s.mem.read p

private theorem stored_at (s : Cpu) (n i : Nat) (earlier : i < n) (limit : n ≤ 4) :
    (stored s n).readSize .q (s.regs.get .rbx + BitVec.ofNat 64 (dest i)) =
      Arm64.rev64 (s.mem.readSize .q (sourceAddress s i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stored, storeLimb]
    by_cases latest : i = n
    · subst i
      exact read64_write64 _ _ _
    · have fit : max (dest i) (dest n) + 8 < 2 ^ 64 := by unfold dest; omega
      have apart : dest i + 8 ≤ dest n ∨ dest n + 8 ≤ dest i := by unfold dest; omega
      rw [word_separate _ _ _ _ _ fit apart]
      exact ih (by omega) (by omega)

attribute [local irreducible] stored encoded

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem encoding_facts (s : Cpu) (input : EncodingInput s) : EncodingFacts s := by
  have facts : PrefixFacts s (encoded s) 4 := by
    unfold encoded
    exact prefix_facts s input 4 (by decide)
  refine ⟨?_, facts.stack, facts.output, facts.live, facts.statusRegister, ?_⟩
  · rw [facts.memory]
    simp only [readLimbs, ← byteView_read64, reverseWords]
    have low := stored_at s 4 3 (by decide) (by decide)
    have midLow := stored_at s 4 2 (by decide) (by decide)
    have midHigh := stored_at s 4 1 (by decide) (by decide)
    have high := stored_at s 4 0 (by decide) (by decide)
    simp only [dest, sourceAddress, Nat.reduceSub, Nat.reduceMul, BitVec.add_zero] at low midLow midHigh high
    rw [low, midLow, midHigh, high]
  · intro p outside
    rw [facts.memory]
    exact stored_outside s input 4 p outside

end Crypto.Kzg.FrToBytes.X86_64
