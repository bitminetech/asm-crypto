import Proofs.Ed25519PublicKey.X86SHAUnpackAdmission
import Proofs.SHA512Block.X86SchedulePublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

structure SHAScheduleMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  origin : s.rip = base + 59#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  read : ∀ j < 640, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + BitVec.ofNat 64 j)
  write : ∀ j < 640, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp + BitVec.ofNat 64 j)

private theorem scheduleReadOffset (sp : Val) (i k : Nat) (fit : k ≤ i) :
    sp + wordOffset i - wordOffset k = sp + wordOffset (i - k) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  simp only [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem scheduleWordPlacement {base auth s} (entry : SHAScheduleMemory base auth s)
    (i : Nat) (min : 16 ≤ i) (fit : i < 80) (index : s.regs.get .rbp = BitVec.ofNat 64 i) :
    MachineSeedAccess decodeChunk blockImage base auth s scheduleWordCode := by
  have cursor : scheduleCursor s = s.regs.get .rsp + wordOffset i := by
    rw [scheduleCursor_eq, index, wordOffset, Nat.mul_comm 8 i, BitVec.ofNat_mul]
  have read (k j : Nat) (le : k ≤ i) (inside : j < 8) :
      canonical (scheduleCursor s - wordOffset k + BitVec.ofNat 64 j) = true ∧
      auth.readable (scheduleCursor s - wordOffset k + BitVec.ofNat 64 j) := by
    rw [cursor, scheduleReadOffset _ _ _ le, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.read _ (by omega)
  have grant : observedDataGrants auth scheduleWordCode s := by
    apply fragmentDataGrants_fromObservations
    · intro op m u
      simp only [scheduleWordCode, scheduleLate, scheduleEarly, scheduleWrite, List.cons_append, List.nil_append,
        List.mem_cons, List.mem_nil_iff, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event observed a access p byte
      have occurred : a ∈ (blockObservation scheduleWordCode s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, observed, access⟩
      rw [scheduleWord_access s entry.live] at occurred
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at occurred
      obtain ⟨j, small, eq⟩ := byte
      subst p
      rcases occurred with rfl | rfl | rfl | rfl | rfl
      · exact read 2 j (by omega) small
      · exact read 15 j (by omega) small
      · exact read 7 j (by omega) small
      · exact read 16 j (by omega) small
      · change j < 8 at small
        change canonical (scheduleCursor s + BitVec.ofNat 64 j) = true ∧ auth.writable _
        rw [cursor, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.write _ (by omega)
  exact fragmentPlacement_fromText (off := 59) (by decide +kernel) entry.origin entry.text entry.code grant
    (scheduleWord_effect s entry.live).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem seedSHASchedule_fromMemory {base auth s} (entry : SHAScheduleMemory base auth s)
    (n i : Nat) (min : 16 ≤ i) (fit : i + n = 80) (index : s.regs.get .rbp = BitVec.ofNat 64 i) :
    SchedulePlacement base auth n s ∧ loaded blockImage base (extendScheduleRun n s) := by
  induction n generalizing s i with
  | zero => exact ⟨.done _, entry.text⟩
  | succ n ih =>
    let mid := run scheduleWordCode s
    let next := run scheduleLatch mid
    have body := scheduleWordPlacement entry i min (by omega) index
    have text := fragment_keepsText body entry.code entry.text
    have step := scheduleWordControl s entry.live
    have live := (scheduleWord_effect s entry.live).2
    have pc : mid.rip = base + 133#64 := by
      rw [show mid.rip = _ from step.1, entry.origin, BitVec.add_assoc]
      rfl
    have back : canonical (mid.rip + 9#64 + (-83#64)) = true := by
      rw [pc]
      simp only [BitVec.add_assoc]
      exact (entry.code.code 59 (by decide +kernel)).1
    have branch := indexLatch_effect mid live 80#64 (-83#64) back
    have jump : MachineSeedAccess decodeChunk blockImage base auth mid scheduleLatch :=
      fragmentPlacement_fromText (off := 133) (by decide +kernel) pc text entry.code
        ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ branch.2.2.1
    have after := fragment_keepsText jump entry.code text
    by_cases done : n = 0
    · subst n
      exact ⟨.more (compressorFragment body) (compressorFragment jump) (.done next), after⟩
    · have nextIndex : next.regs.get .rbp = BitVec.ofNat 64 (i + 1) := by
        rw [show next.regs = _ from branch.1, Regs.get_set_same, show mid.regs.get .rbp = _ from step.2.2.1,
          index, BitVec.ofNat_add]
      have nextSP : next.regs.get .rsp = s.regs.get .rsp := by
        rw [show next.regs = _ from branch.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rsp)]
        exact step.2.1
      have less : BitVec.ofNat 64 (i + 1) < 80#64 := by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change i + 1 < 80
        omega
      have nextPC : next.rip = base + 59#64 := by
        rw [show next.rip = _ from branch.2.2.2, show mid.regs.get .rbp = _ from step.2.2.1,
          index, ← show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add i 1,
          if_pos less, pc]
        simp only [BitVec.add_assoc]
        rfl
      have nextMemory : SHAScheduleMemory base auth next :=
        ⟨nextPC, after, entry.code, branch.2.2.1,
          by intro j h; rw [nextSP]; exact entry.read j h,
          by intro j h; rw [nextSP]; exact entry.write j h⟩
      have later := ih nextMemory (i + 1) (by omega) (by omega) nextIndex
      exact ⟨.more (compressorFragment body) (compressorFragment jump) later.1, later.2⟩

end Crypto.Ed25519.PublicKey.X86_64
