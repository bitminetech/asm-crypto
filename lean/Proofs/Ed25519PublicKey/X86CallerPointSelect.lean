import Proofs.Ed25519PublicKey.X86CallerPointMask

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X86_64.FieldReplay (loaded)

private theorem selectionGrant (s : Cpu) (auth : Authority) (i : Fin 16) (live : s.ms = none)
    (cursor : s.regs.get .rcx = wordOffset i.val)
    (left : FieldReadBytes auth (s.regs.get .rsp) 256) (write : FieldWriteBytes auth (s.regs.get .rsp) 128) :
    observedDataGrants auth mulSelectWord s := by
  apply fragmentDataGrants_fromObservations
  · intro instr member u
    simp only [mulSelectWord, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro event seen a member p contains
    have access : a ∈ (blockObservation mulSelectWord s).flatMap (fun e => e.2.2) :=
      List.mem_flatMap.mpr ⟨event, seen, member⟩
    rw [blockObservation_eq_scalar, selectWord_observed s i live cursor] at access
    simp only [selectEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at access
    obtain ⟨j, fit, addr⟩ := contains
    subst p
    have h := i.isLt
    rcases access with rfl | rfl | rfl
    all_goals change j < 8 at fit
    all_goals simp only [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact left (8 * i.val + j) (by omega)
    · exact left (8 * i.val + 128 + j) (by omega)
    · exact write (8 * i.val + j) (by omega)

private def CallerSelectPrefix (base : Val) (auth : Authority) (s : Cpu) (n : Nat) : Prop :=
  loaded pointMulImage base (selectPrefix s n) ∧
  ∀ i : Fin 16, i.val < n → PointMulAccess base auth (selectPrefix s i.val) mulSelectWord

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem callerSelect_prefix {base auth s pick} (n : Nat) (bound : n ≤ 16)
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (pc : s.rip = base + 426#64) (ready : SelectLoopPlacement s pick)
    (left : FieldReadBytes auth (s.regs.get .rsp) 256) (write : FieldWriteBytes auth (s.regs.get .rsp) 128) :
    CallerSelectPrefix base auth s n := by
  induction n with
  | zero => exact ⟨text, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨loadedPrefix, earlier⟩ := ih (by omega)
    let i : Fin 16 := ⟨n, by omega⟩
    let mid := selectPrefix s n
    have view := selectPrefix_effect s pick ready n (by omega)
    have after := selectPrefix_effect s pick ready (n + 1) bound
    have origin : mid.rip = base + 426#64 := by
      rw [show mid.rip = _ from view.pc, if_pos (by omega : n < 16), BitVec.add_zero]
      exact pc
    have grant := selectionGrant mid auth i view.live view.cursor (view.stack.symm ▸ left) (view.stack.symm ▸ write)
    have place : PointMulAccess base auth mid mulSelectWord :=
      fragmentPlacement_fromText (off := 426) (by decide +kernel) origin loadedPrefix code grant after.live
    refine ⟨fragment_keepsText place code loadedPrefix, ?_⟩
    intro j used
    by_cases before : j.val < n
    · exact earlier j before
    · have eq : j = i := Fin.ext (by dsimp [i]; omega)
      subst j
      exact place

private theorem live_afterLatch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip - 101#64) = true) : (run mulLatchCode s).ms = none := by
  let next := step Crypto.X25519.Invert.X86_64.decrement s
  have effect := Crypto.X25519.Invert.X86_64.decrement_effect s live
  have nextPC : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have branchPC : next.rip + 2#64 + (-107#64) = s.rip - 101#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  change (step ⟨.jcc .ge (-107#64), 2⟩ next).ms = none
  rw [step_jcc _ _ nextLive (by intro _; rw [branchPC]; exact target)]
  split <;> exact nextLive

structure CallerPointSelection (base : Val) (auth : Authority) (s : Cpu) : Prop where
  words : ∀ i : Fin 16, PointMulAccess base auth (selectPrefix s i.val) mulSelectWord
  latch : PointMulAccess base auth (selectPrefix s 16) mulLatchCode
  stack : (selectPrefix s 16).regs.get .rsp = s.regs.get .rsp
  index : (selectPrefix s 16).regs.get .r12 = s.regs.get .r12
  live : (run mulLatchCode (selectPrefix s 16)).ms = none

set_option maxRecDepth 8192 in
theorem callerPointSelect_fromMemory {base auth s pick}
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (pc : s.rip = base + 426#64) (ready : SelectLoopPlacement s pick)
    (left : FieldReadBytes auth (s.regs.get .rsp) 256) (write : FieldWriteBytes auth (s.regs.get .rsp) 128) :
    CallerPointSelection base auth s := by
  let done := selectPrefix s 16
  obtain ⟨endText, places⟩ := callerSelect_prefix 16 (by decide) code text pc ready left write
  have endView := selectPrefix_effect s pick ready 16 (by decide)
  have endPC : done.rip = base + 464#64 := by
    rw [show done.rip = _ from endView.pc, if_neg (by decide : ¬ (16 : Nat) < 16), pc, BitVec.add_assoc]
    rfl
  have target : canonical (done.rip - 101#64) = true := by
    rw [endPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (code.code 363 (by decide +kernel)).1
  have live := live_afterLatch done endView.live target
  have permitted : observedDataGrants auth mulLatchCode done := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have endPlacement : PointMulAccess base auth done mulLatchCode :=
    fragmentPlacement_fromText (off := 464) (by decide +kernel) endPC endText code permitted live
  exact ⟨fun i => places i i.isLt, endPlacement, endView.stack, endView.index, live⟩

end Crypto.Ed25519.PublicKey.X86_64
