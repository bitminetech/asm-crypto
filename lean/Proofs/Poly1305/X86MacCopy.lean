import Proofs.Poly1305.X86MacTailCode

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.ChaCha20.X86_64 (execute)

def macTailCopies : Nat → List Instr
  | 0 => []
  | n + 1 => macTailCopies n ++ macTailCopy

structure MacCopyPrefix (before out : Cpu) (n : Nat) : Prop where
  index : out.regs.get .rcx = BitVec.ofNat 64 n
  pc : out.rip = if n < macTailCount before then before.rip else before.rip + 16#64
  live : out.ms = none
  stack : out.regs.get .rsp = before.regs.get .rsp
  source : macTailSource out = macTailSource before
  count : out.regs.get .r14 = before.regs.get .r14
  tag : out.regs.get .r12 = before.regs.get .r12
  bytes : ∀ i < n, out.mem.read (macTailTarget before + BitVec.ofNat 64 i) =
    before.mem.read (macTailSource before + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - macTailTarget before).toNat → out.mem.read p = before.mem.read p

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6800000 in
theorem mac_copy_prefix (s : Cpu) (n : Nat) (live : s.ms = none) (pc : canonical s.rip = true) (index : s.regs.get .rcx = 0#64)
    (nonzero : 0 < macTailCount s) (short : macTailCount s < 16) (fits : n ≤ macTailCount s)
    (apart : ∀ i < macTailCount s, 16 ≤ (macTailSource s + BitVec.ofNat 64 i - macTailTarget s).toNat) :
    MacCopyPrefix s (execute (macTailCopies n) s) n := by
  induction n with
  | zero =>
    have empty : execute (macTailCopies 0) s = s := by rw [macTailCopies, execute]; rfl
    rw [empty]
    exact ⟨index, (if_pos nonzero).symm, live, rfl, rfl, rfl, rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := execute (macTailCopies n) s
    have before : MacCopyPrefix s mid n := ih (by omega)
    have count : macTailCount mid = macTailCount s := congrArg BitVec.toNat before.count
    have target : macTailTarget mid = macTailTarget s := by rw [macTailTarget, macTailTarget, before.stack]
    have back : mid.rip = s.rip := by rw [before.pc, if_pos (by omega : n < macTailCount s)]
    let out := execute macTailCopy mid
    obtain ⟨memory, advanced, moved, running, regs⟩ := mac_tail_copy_effect mid before.live (back.symm ▸ pc)
    have counter : out.regs.get .rcx = BitVec.ofNat 64 (n + 1) := by rw [advanced, before.index, BitVec.ofNat_add]
    have nextNat : (mid.regs.get .rcx + 1#64).toNat = n + 1 := by
      rw [← advanced, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have finish : out.rip = if n + 1 < macTailCount s then s.rip else s.rip + 16#64 := by
      rw [moved, nextNat, count, back]
    have written : out.mem = mid.mem.write (macTailTarget s + BitVec.ofNat 64 n)
        (mid.mem.read (macTailSource s + BitVec.ofNat 64 n)) := by
      rw [memory, target, before.source, before.index]
    simp only [macTailCopies, execute_append]
    refine ⟨counter, finish, running, (regs .rsp (by decide) (by decide)).trans before.stack,
      (regs .rsi (by decide) (by decide)).trans before.source,
      (regs .r14 (by decide) (by decide)).trans before.count,
      (regs .r12 (by decide) (by decide)).trans before.tag, ?_, ?_⟩
    · intro i inside
      by_cases last : i = n
      · subst i
        rw [written, Mem.read_write_same]
        exact before.frame _ (by have h := apart n (by omega); omega)
      · rw [written, Mem.read_write_ne]
        · exact before.bytes i (by omega)
        · intro same
          have eq := congrArg (fun p => (p - macTailTarget s).toNat) same
          simp only [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at eq
          exact last eq
    · intro p outside
      rw [written, Mem.read_write_ne]
      · exact before.frame p (by omega)
      · intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
        omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7100000 in
theorem mac_copy_replay {base : Word} {a : Authority} (s : Cpu) (n : Nat)
    (pc : s.rip = routineAddress base .authenticate + 0x68#64)
    (code : loaded macInstructions (routineAddress base .authenticate) s)
    (grants : CodeAuthority macInstructions (routineAddress base .authenticate) a)
    (live : s.ms = none) (canonicalPC : canonical s.rip = true) (index : s.regs.get .rcx = 0#64)
    (nonzero : 0 < macTailCount s) (short : macTailCount s < 16) (fits : n ≤ macTailCount s)
    (apart : ∀ i < macTailCount s, 16 ≤ (macTailSource s + BitVec.ofNat 64 i - macTailTarget s).toNat)
    (sourceRead : ∀ i < macTailCount s, Readable a (macTailSource s + BitVec.ofNat 64 i))
    (targetWrite : ∀ i < macTailCount s, Writable a (macTailTarget s + BitVec.ofNat 64 i)) :
    ∃ events, Replay macInstructions (routineAddress base .authenticate) a s (macTailCopies n) events (execute (macTailCopies n) s) := by
  induction n with
  | zero =>
    have done : execute (macTailCopies 0) s = s := by rw [macTailCopies, execute]; rfl
    rw [done]
    exact ⟨[], .nil _⟩
  | succ n ih =>
    obtain ⟨first, front⟩ := ih (by omega)
    let current := execute (macTailCopies n) s
    have facts := mac_copy_prefix s n live canonicalPC index nonzero short (by omega) apart
    have mid : current.rip = routineAddress base .authenticate + 0x68#64 := by
      rw [facts.pc, if_pos (by omega : n < macTailCount s), pc]
    have valid : canonical current.rip = true := by rw [mid, ← pc]; exact canonicalPC
    have data : DataGrants a macTailCopy current := by
      apply data_grants_of_events (mac_tail_copy_accesses current facts.live)
      rw [facts.source, facts.index, show macTailTarget current = macTailTarget s by
        rw [macTailTarget, macTailTarget, facts.stack]]
      intro access member p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · obtain ⟨j, hj, rfl⟩ := hp
        change j < 1 at hj
        have h : j = 0 := by omega
        rw [h, BitVec.add_zero]
        exact sourceRead n (by omega)
      · obtain ⟨j, hj, rfl⟩ := hp
        change j < 1 at hj
        have h : j = 0 := by omega
        rw [h, BitVec.add_zero]
        exact targetWrite n (by omega)
    have loaded := (front.linked (routines := macRoutines) (r := .authenticate) (by simp [macRoutines])).keeps_code grants code
    obtain ⟨last, back⟩ := fragment_replay mac_fragments_checked.2.2.2.2.1 mid loaded grants data
      (mac_tail_copy_effect _ facts.live valid).2.2.2.1
    exact ⟨first ++ last, by simpa only [macTailCopies, execute_append] using front.append back⟩

end Crypto.Poly1305.X86_64
