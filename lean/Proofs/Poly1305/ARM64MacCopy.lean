import Proofs.Poly1305.ARM64MacTail
import Proofs.Poly1305.ARM64PolyCalls

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_byte)

def macCopyPath : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => macCopyPath n ++ macTailCopy

structure MacCopyGrants (s : Arm64.State) : Prop where
  short : macTailCount s < 16
  nonzero : 0 < macTailCount s
  index : s.readReg64 .x11 = 0#64
  input : ∀ i < macTailCount s, s.mem.canRead (macTailSource s + BitVec.ofNat 64 i) 1 = true
  output : ∀ i < 16, s.mem.canWrite (s.readReg64 .x13 + BitVec.ofNat 64 i) 1 = true
  separate : ∀ i < macTailCount s, 16 ≤ (macTailSource s + BitVec.ofNat 64 i - s.readReg64 .x13).toNat

structure MacCopyResult (before after : Arm64.State) (n : Nat) : Prop where
  pc : after.pc = if n < macTailCount before then before.pc else before.pc + 20#64
  index : after.readReg64 .x11 = BitVec.ofNat 64 n
  stack : after.sp = before.sp
  status : after.status = before.status
  count : after.readReg64 .x9 = before.readReg64 .x9
  source : macTailSource after = macTailSource before
  target : after.readReg64 .x13 = before.readReg64 .x13
  tag : after.readReg64 .x21 = before.readReg64 .x21
  copied : ∀ i < n, after.mem.read8 (before.readReg64 .x13 + BitVec.ofNat 64 i) =
    before.mem.read8 (macTailSource before + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - before.readReg64 .x13).toNat → after.mem.cells p = before.mem.cells p
  canRead : ∀ p w, before.mem.canRead p w = true → after.mem.canRead p w = true
  canWrite : ∀ p w, after.mem.canWrite p w = before.mem.canWrite p w

attribute [local irreducible] macTailCopy

set_option maxHeartbeats 6800000 in
theorem mac_copy (s : Arm64.State) (n : Nat) (grants : MacCopyGrants s)
    (fits : n ≤ macTailCount s) : MacCopyResult s (runDecoded (macCopyPath n) s) n := by
  induction n with
  | zero =>
    exact ⟨by simp [macCopyPath, runDecoded, grants.nonzero], grants.index, rfl, rfl, rfl, rfl, rfl, rfl,
      fun i hit => (Nat.not_lt_zero i hit).elim, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := runDecoded (macCopyPath n) s
    have result : MacCopyResult s mid n := ih (by omega)
    have active : n < macTailCount s := by omega
    have positive : macTailCount mid = macTailCount s := congrArg BitVec.toNat result.count
    have read : mid.mem.canRead (macTailSource mid + mid.readReg64 .x11) 1 = true := by
      rw [result.source, result.index]
      exact result.canRead _ _ (grants.input _ active)
    have write : mid.mem.canWrite (mid.readReg64 .x13 + mid.readReg64 .x11) 1 = true := by
      rw [result.target, result.index, result.canWrite]
      exact grants.output _ (active.trans grants.short)
    let out := runDecoded macTailCopy mid
    obtain ⟨memory, index, pc, sp, status, src, dst, cnt, tag⟩ := mac_tail_copy_effect mid read write
    have advanced : out.readReg64 .x11 = BitVec.ofNat 64 (n + 1) := by
      rw [index, result.index, BitVec.ofNat_add]
    have i : (mid.readReg64 .x11 + 1#64).toNat = n + 1 := by
      rw [← index, advanced, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := grants.short; omega)]
    have outPC : out.pc = if n + 1 < macTailCount s then s.pc else s.pc + 20#64 := by
      rw [pc, i, positive, result.pc, if_pos active]
    have written : out.mem = mid.mem.write8 (s.readReg64 .x13 + BitVec.ofNat 64 n)
        (mid.mem.read8 (macTailSource s + BitVec.ofNat 64 n)) := by
      rw [memory, result.target, result.source, result.index]
    simp only [macCopyPath, run_append]
    refine ⟨outPC, advanced, sp.trans result.stack, status.trans result.status, cnt.trans result.count,
      src.trans result.source, dst.trans result.target, tag.trans result.tag, ?_, ?_, ?_, ?_⟩
    · intro j hit
      by_cases last : j = n
      · subst j
        rw [written, read8_write8, if_pos rfl]
        have bound := grants.short
        have distance := grants.separate n active
        exact read8_of_cell _ (result.frame _ (by omega))
      · rw [written, read8_write8, if_neg ?_]
        · exact result.copied _ (by omega)
        · intro eq
          have offset : BitVec.ofNat 64 j = BitVec.ofNat 64 n := by simpa only [BitVec.add_right_inj] using eq
          have idx := congrArg BitVec.toNat offset
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := grants.short; omega : j < 2 ^ 64),
            Nat.mod_eq_of_lt (by have := grants.short; omega : n < 2 ^ 64)] at idx
          exact last idx
    · intro p away
      rw [written, cells_write8_outside]
      · exact result.frame p (by omega)
      · intro eq
        rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := grants.short; omega)] at away
        omega
    · intro p w permitted
      rw [written]
      exact canRead_write8 _ _ _ _ _ (result.canRead _ _ permitted)
    · intro p w
      rw [written, canWrite_write8, result.canWrite]

abbrev macImage := routineImage macInstructions

theorem mac_tail_setup_checked : checkStraightLine macImage 104 macTailSetup = true := by decide +kernel
theorem mac_tail_copy_checked : checkStraightLine macImage 124 macTailCopy = true := by decide +kernel
theorem mac_tail_args_checked : checkStraightLine macImage 144 macTailArgs = true := by decide +kernel

theorem mac_copy_local (n : Nat) : (macCopyPath n).all localInstruction = true := by
  have allowed := checkStraightLine_permitted mac_tail_copy_checked
  induction n with
  | zero => rfl
  | succ n ih => simp [macCopyPath, ih, allowed]

set_option maxHeartbeats 5200000 in
theorem mac_copy_replay {base : Word} (s : Arm64.State) (n : Nat) (pc : s.pc = base + 124#64)
    (loaded : (macImage base).CodeLoaded s.mem) (live : s.status = .Running)
    (grants : MacCopyGrants s) (fits : n ≤ macTailCount s) :
    ∃ events, Replay (macImage base) s (macCopyPath n) events (runDecoded (macCopyPath n) s) := by
  induction n with
  | zero => exact ⟨[], .nil s live⟩
  | succ n ih =>
    have before := mac_copy s n grants (by omega)
    have after := mac_copy s (n + 1) grants fits
    obtain ⟨front, prefixRun⟩ := ih (by omega)
    have position : (runDecoded (macCopyPath n) s).pc = base + 124#64 := by
      rw [before.pc, if_pos (by omega : n < macTailCount s), pc]
    have running : (runDecoded macTailCopy (runDecoded (macCopyPath n) s)).status = .Running := by
      simpa only [macCopyPath, run_append] using after.status.trans live
    obtain ⟨back, finalRun⟩ := fragment_replay mac_tail_copy_checked position
      (prefixRun.keeps_code (mac_copy_local n) loaded) running
    exact ⟨front ++ back, by simpa only [macCopyPath, run_append] using prefixRun.append finalRun⟩

end Crypto.Poly1305.ARM64
