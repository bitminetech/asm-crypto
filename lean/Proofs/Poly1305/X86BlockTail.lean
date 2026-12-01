import Proofs.Poly1305.X86Blocks
import Proofs.Poly1305.MessageMemory

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside)
open Crypto.X86_64 (byteView byteView_read)

theorem execute_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

def tailCopyCode : Nat → List Instr
  | 0 => []
  | n + 1 => tailCopyCode n ++ copyTailByte

structure TailPrefix (before after : Cpu) (n : Nat) : Prop where
  index : after.regs.get .rdx = BitVec.ofNat 64 n
  pc : after.rip = if n < remaining before then before.rip else before.rip + 15#64
  live : after.ms = none
  regs : ∀ r, r ≠ .rdx → r ≠ .rax → after.regs.get r = before.regs.get r
  bytes : ∀ i < n, after.mem.read (before.regs.get .rsp + BitVec.ofNat 64 i) =
    before.mem.read (before.regs.get .rsi + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - before.regs.get .rsp).toNat → after.mem.read p = before.mem.read p

attribute [local irreducible] copyTailByte

set_option maxHeartbeats 5300000 in
theorem copy_tail_prefix (s : Cpu) (n : Nat) (live : s.ms = none) (index : s.regs.get .rdx = 0#64)
    (canonicalTarget : canonical s.rip = true)
    (nonzero : 0 < remaining s) (short : remaining s < 16) (fits : n ≤ remaining s)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    TailPrefix s (execute (tailCopyCode n) s) n := by
  induction n with
  | zero =>
    exact ⟨index, by simp [tailCopyCode, execute, nonzero], live,
      fun _ _ _ => rfl, fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := execute (tailCopyCode n) s
    have before : TailPrefix s mid n := ih (by omega)
    have active : n < remaining s := by omega
    have pc : mid.rip = s.rip := by rw [before.pc, if_pos active]
    have stack := before.regs .rsp (by decide) (by decide)
    have source := before.regs .rsi (by decide) (by decide)
    have count : remaining mid = remaining s :=
      congrArg BitVec.toNat (before.regs .rcx (by decide) (by decide))
    let out := execute copyTailByte mid
    obtain ⟨memory, advanced, branch, finalLive, regs⟩ :=
      copy_tail_byte mid before.live (pc.symm ▸ canonicalTarget)
    have counter : out.regs.get .rdx = BitVec.ofNat 64 (n + 1) := by
      rw [advanced, before.index, BitVec.ofNat_add]
    have nextNat : (mid.regs.get .rdx + 1#64).toNat = n + 1 := by
      rw [← advanced, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have finish : out.rip = if n + 1 < remaining s then s.rip else s.rip + 15#64 := by
      rw [branch, nextNat, count, pc]
    have written : out.mem = mid.mem.write (s.regs.get .rsp + BitVec.ofNat 64 n)
        (mid.mem.read (s.regs.get .rsi + BitVec.ofNat 64 n)) := by
      rw [memory, stack, source, before.index]
    simp only [tailCopyCode, execute_append]
    refine ⟨counter, finish, finalLive, fun r a b => (regs r a b).trans (before.regs r a b), ?_, ?_⟩
    · intro i copied
      by_cases last : i = n
      · subst i
        rw [written, Mem.read_write_same]
        exact before.frame _ (by have := apart n active; omega)
      · rw [written, Mem.read_write_ne]
        · exact before.bytes i (by omega)
        · intro same
          have offsets : BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
            simpa only [BitVec.add_right_inj] using same
          have eq := congrArg BitVec.toNat offsets
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at eq
          exact last eq
    · intro p outside
      rw [written, Mem.read_write_ne]
      · exact before.frame p (by omega)
      · intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
        omega

def prepareTailCode (n : Nat) : List Instr := clearTail ++ tailCopyCode n ++ selectTail

structure TailData (before after : Cpu) (n : Nat) : Prop where
  pc : after.rip = before.rip + 42#64
  live : after.ms = none
  source : after.regs.get .rsi = before.regs.get .rsp
  count : after.regs.get .rcx = 16#64
  regs : ∀ r, r ≠ .rdx → r ≠ .rax → r ≠ .rsi → r ≠ .rcx → after.regs.get r = before.regs.get r
  bytes : ∀ i < 16, after.mem.read (before.regs.get .rsp + BitVec.ofNat 64 i) =
    if i < n then before.mem.read (before.regs.get .rsi + BitVec.ofNat 64 i) else 0#8
  frame : ∀ p, 16 ≤ (p - before.regs.get .rsp).toNat → after.mem.read p = before.mem.read p

private theorem padded_bytes (m : Arm64.Memory) (sp : Word) (i : Nat) (hi : i < 16) :
    (writeWords m sp (fun _ => 0#64) 2).read8 (sp + BitVec.ofNat 64 i) = 0#8 := by
  let j : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have addr : sp + BitVec.ofNat 64 i = (sp + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 j.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    dsimp [j]
    omega
  rw [addr, writeWords_byte _ _ _ 2 (i / 8) j (by omega) (by decide)]
  simp

attribute [local irreducible] clearTail selectTail execute

set_option maxHeartbeats 5900000 in
theorem prepare_tail (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip + 19#64) = true)
    (nonzero : 0 < remaining s) (short : remaining s < 16)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    TailData s (execute (prepareTailCode (remaining s)) s) (remaining s) := by
  let cleared := execute clearTail s
  let copied := execute (tailCopyCode (remaining s)) cleared
  let out := execute selectTail copied
  obtain ⟨zeroed, atCopy, clearRegs, clearLive⟩ := clear_tail s live
  have padding : byteView cleared.mem = writeWords (byteView s.mem) (s.regs.get .rsp) (fun _ => 0#64) 2 := by
    rw [zeroed]
    simp [writeWords]
  have clearPreserves (r : GPR) (keep : r ≠ .rdx) :
      cleared.regs.get r = s.regs.get r := by rw [clearRegs, Regs.get_set_ne _ _ _ _ (Ne.symm keep)]
  have stack := clearPreserves .rsp (by decide)
  have source := clearPreserves .rsi (by decide)
  have idx : cleared.regs.get .rdx = 0#64 := by rw [clearRegs, Regs.get_set_same]
  have count : remaining cleared = remaining s := congrArg BitVec.toNat (clearPreserves .rcx (by decide))
  have copiedTail : TailPrefix cleared copied (remaining s) :=
    copy_tail_prefix cleared (remaining s) clearLive idx (atCopy.symm ▸ canonicalTarget)
      (by rwa [count]) (by rwa [count]) (by rw [count])
      (fun i inside => by rw [stack, source]; exact apart i (by rwa [← count]))
  have copiedPC : copied.rip = s.rip + 34#64 := by
    rw [copiedTail.pc, count, if_neg (Nat.lt_irrefl _), atCopy, BitVec.add_assoc]
    rfl
  obtain ⟨pc, memory, running, regs⟩ := select_tail copied copiedTail.live
  have pcOut : out.rip = s.rip + 42#64 := by rw [pc, copiedPC, BitVec.add_assoc]; rfl
  have src : out.regs.get .rsi = s.regs.get .rsp := by
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same,
      copiedTail.regs .rsp (by decide) (by decide), stack]
  have len : out.regs.get .rcx = 16#64 := by rw [regs, Regs.get_set_same]
  have preserve (r : GPR) (i : r ≠ .rdx) (a : r ≠ .rax) (b : r ≠ .rsi) (c : r ≠ .rcx) :
      out.regs.get r = s.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ (Ne.symm c), Regs.get_set_ne _ _ _ _ (Ne.symm b),
      copiedTail.regs r i a, clearPreserves r i]
  have outside (p : Word) (away : 16 ≤ (p - s.regs.get .rsp).toNat) : cleared.mem.read p = s.mem.read p := by
    rw [← byteView_read cleared.mem p, padding]
    exact Crypto.ARM64.Imported.read8_of_cell _ (writeWords_outside _ _ _ 2 _ away)
  simp only [prepareTailCode, execute_append]
  refine ⟨pcOut, running, src, len, preserve, ?_, ?_⟩
  · intro i hi
    rw [memory, ← stack]
    by_cases found : i < remaining s
    · rw [if_pos found, copiedTail.bytes i found, source]
      exact outside _ (apart i found)
    · rw [if_neg found, copiedTail.frame, stack, ← byteView_read cleared.mem, padding]
      · exact padded_bytes _ _ _ hi
      · rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
  · intro p away
    rw [memory, copiedTail.frame p (by rw [stack]; omega)]
    exact outside p away

end Crypto.Poly1305.X86_64
