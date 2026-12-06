import Proofs.SHA512OneShot.X86CallerExtraBlock

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.X86_64 (hashAddress)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.X86_64 (byteView byteView_read byteView_write64 read64_write64)
open Crypto.Poly1305.X86_64 (callerStack)

private theorem clearMemory_view (m : Mem) (buffer : Val) (n : Nat) :
    byteView (clearMemory m buffer n) = writeWords (byteView m) buffer (fun _ => 0#64) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [clearMemory, writeWords, byteView_write64, ih]

private theorem clearMemory_zero (m : Mem) (buffer : Val) (j : Nat) (fits : j < 112) :
    (clearMemory m buffer 14).read (buffer + BitVec.ofNat 64 j) = 0#8 := by
  let i := j / 8
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have num : 8 * i + k.val = j := by dsimp [i, k]; omega
  have form : buffer + BitVec.ofNat 64 j = buffer + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, num]
  rw [← byteView_read, clearMemory_view, form, writeWords_byte _ _ _ 14 i k (by dsimp [i]; omega) (by decide)]
  exact (show ∀ k : Fin 8, (0#64).extractLsb' (8 * k.val) 8 = 0#8 by decide +kernel) k

private theorem clearMemory_keep (m : Mem) (buffer p : Val) (apart : 112 ≤ (p - buffer).toNat) :
    (clearMemory m buffer 14).read p = m.read p := by
  rw [← byteView_read, clearMemory_view, ← byteView_read m]
  exact read8_of_cell _ (writeWords_outside _ _ _ 14 _ apart)

structure ReadyLengthMemory (entry out : Cpu) (count : Val) : Prop where
  short : (count &&& 127#64).toNat < 112 → out.mem = entry.mem
  zeros : 112 ≤ (count &&& 127#64).toNat → ∀ j < 112,
    out.mem.read (entry.regs.get .r12 + BitVec.ofNat 64 j) = 0#8
  outside : ∀ p,
    (112 ≤ (count &&& 127#64).toNat → 704 ≤ (p - (entry.regs.get .rsp - 704#64)).toNat) →
      64 ≤ (p - entry.regs.get .rbx).toNat → 112 ≤ (p - entry.regs.get .r12).toNat →
      out.mem.read p = entry.mem.read p

set_option maxRecDepth 8192 in
theorem readyLength_memory (s : Cpu) (count : Val) (first : Block) (ready : OptionalInput s count first) :
    ReadyLengthMemory s (readyLength s (count &&& 127#64).toNat) count := by
  let n := (count &&& 127#64).toNat
  let branch := chooseLength s
  let entered := extraEntry s
  let returned := extraReturned s
  let opened := afterClearIndex s
  let out := readyLength s n
  have selected := padBranch_effect s count ready.live ready.len ready.short
  by_cases short : n < 112
  · have mem : out.mem = s.mem := by
      rw [show out = branch from if_pos short, show branch.mem = _ from selected.memory]
    exact ⟨fun _ => mem, fun h => False.elim ((Nat.not_le_of_gt short) h), fun p _ _ _ => congrArg (fun m => m.read p) mem⟩
  · have long := Nat.le_of_not_gt short
    have branchPC : branch.rip = s.rip + 14#64 := by
      rw [show branch.rip = _ from selected.cursor, if_neg short]
    have launch := finalCall_effect branch 183#64 selected.live (by
      rw [branchPC, BitVec.add_assoc, BitVec.add_assoc]; exact ready.linked long)
    have compressed : CompressorResult entered returned [first] := runCompressor_result entered [first] (ready.compressed long)
    have clear := selectedClear returned compressed.live
    have reg : opened.regs.get .r12 = s.regs.get .r12 :=
      clear.2.1.trans ((compressed.saved 2).trans (launch.ptr.trans selected.buffer))
    have returnPC : returned.rip = s.rip + 30#64 := by
      rw [show returned.rip = _ from compressed.cursor, show entered.mem = _ from launch.memory,
        show entered.regs.get .rsp = _ from launch.stack, read64_write64, branchPC, BitVec.add_assoc]
      rfl
    have clearPC : canonical opened.rip = true := by
      rw [show opened.rip = _ from clear.2.2.2.1, returnPC, BitVec.add_assoc]
      exact ready.clear long
    have updated := clearPrefix_effect opened clear.1 clear.2.2.2.2 clearPC 14 (by decide)
    have mem : out.mem = clearMemory returned.mem (s.regs.get .r12) 14 := by
      rw [show out = clearPrefix opened 14 from if_neg short, updated.memory, reg, show opened.mem = _ from clear.2.2.1]
    refine ⟨fun h => False.elim (short h), ?_, ?_⟩
    · intro _ j fits
      rw [mem]
      exact clearMemory_zero _ _ _ fits
    · intro p below hash buf
      have workBase : callerStack entered 648#64 = s.regs.get .rsp - 704#64 := by
        rw [Crypto.Poly1305.X86_64.callerStack, show entered.regs.get .rsp = _ from launch.stack,
          show branch.regs.get .rsp = _ from selected.stack, BitVec.sub_sub, BitVec.sub_sub]
        rfl
      have pushed : 8 ≤ (p - (branch.regs.get .rsp - 8#64)).toNat := by
        rw [show branch.regs.get .rsp = _ from selected.stack]
        have slot : s.regs.get .rsp - 8#64 = s.regs.get .rsp - 704#64 + 696#64 := by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        rw [slot]
        exact frameOffset p _ 696 704 8 (by decide) (by decide) (below long)
      have far : 696 ≤ (p - callerStack entered 648#64).toNat := by
        rw [workBase]
        exact (by decide : 696 ≤ 704).trans (below long)
      have apart : 64 ≤ (p - hashAddress entered).toNat := by
        rw [show hashAddress entered = _ from launch.hash, show branch.regs.get .rbx = _ from selected.context]
        exact hash
      have same : returned.mem.read p = entered.mem.read p := compressed.outside p far apart
      change out.mem.read p = s.mem.read p
      rw [mem, clearMemory_keep _ _ _ buf, same, show entered.mem = _ from launch.memory,
        store64_outside _ _ _ _ pushed, show branch.mem = _ from selected.memory]

end Crypto.SHA512OneShot.X86_64
