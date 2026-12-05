import Proofs.BlsFpPow.X86Seed

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord execute_append loadWord load_word_effect saveWord save_word_effect)
open Crypto.X25519.Invert.X86_64 (transfer transfer_effect)
open Crypto.X86_64 (byteView_read64)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def advancePointers : List Instr := [leaWord .rcx .rcx 8#64 4, leaWord .rdx .rdx 8#64 4]

def movingWord : List Instr := transfer .rcx .rdx 0 0 3 3 ++ advancePointers

def movingCopy (n : Nat) : List Instr := (List.replicate n movingWord).flatten

set_option maxRecDepth 16000 in
theorem moving_sites :
    checkSpan 89 (movingCopy 6) = true ∧ checkSpan 336 (movingCopy 6) = true ∧
    checkSpan 556 (movingCopy 6) = true := by decide +kernel

theorem lea_word_effect (s : Cpu) (dst src : GPR) (d : Val) (len : Nat) (running : s.ms = none) :
    step (leaWord dst src d len) s = { s with
      regs := s.regs.set dst (s.regs.get src + d)
      rip := s.rip + BitVec.ofNat 64 len } := by
  rw [leaWord, step_lea _ _ _ running rfl]
  simp [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

structure MovedWord (s t : Cpu) : Prop where
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rcx))
  source : t.regs.get .rcx = s.regs.get .rcx + 8#64
  destination : t.regs.get .rdx = s.regs.get .rdx + 8#64
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + 14#64

set_option maxRecDepth 12000 in
theorem moving_word (s : Cpu) (live : s.ms = none) : MovedWord s (execute movingWord s) := by
  let written := execute (transfer .rcx .rdx 0 0 3 3) s
  let bumped := step (leaWord .rcx .rcx 8#64 4) written
  obtain ⟨memory, running, untouched⟩ := transfer_effect s .rcx .rdx 0 0 3 3 live (by decide)
  have first := lea_word_effect written .rcx .rcx 8#64 4 running
  have active : bumped.ms = none := (congrArg Cpu.ms first).trans running
  have second := lea_word_effect bumped .rdx .rdx 8#64 4 active
  have writtenPC : written.rip = s.rip + 6#64 := by
    let loaded := step (loadWord .rax .rcx 0#64 3) s
    have read := load_word_effect s .rax .rcx 0#64 3 live
    change (step (saveWord .rdx 0#64 .rax 3) loaded).rip = _
    have loadedLive : loaded.ms = none := (congrArg Cpu.ms read).trans live
    rw [save_word_effect _ _ _ _ _ loadedLive]
    change loaded.rip + 3#64 = _
    rw [show loaded.rip = _ from congrArg Cpu.rip read, BitVec.add_assoc]
    rfl
  rw [movingWord, execute_append]
  change MovedWord s (step (leaWord .rdx .rdx 8#64 4) bumped)
  have bumpedEffect : bumped = _ := first
  rw [second, bumpedEffect]
  refine ⟨?_, ?_, ?_, ?_, running, ?_⟩
  · simpa using memory
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_same, untouched .rcx (by decide)]
  · rw [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rdx), untouched .rdx (by decide)]
  · intro r ar cr dr
    rw [Regs.get_set_ne _ _ _ _ (fun h => dr h.symm), Regs.get_set_ne _ _ _ _ (fun h => cr h.symm), untouched r ar]
  · change written.rip + 4#64 + 4#64 = _
    rw [writtenPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl

structure MovedCopy (s t : Cpu) (n : Nat) : Prop where
  memory : t.mem = writes s.mem (s.regs.get .rdx)
    (fun i => s.mem.readSize .q (s.regs.get .rcx + BitVec.ofNat 64 (8 * i))) n
  source : t.regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 (8 * n)
  destination : t.regs.get .rdx = s.regs.get .rdx + BitVec.ofNat 64 (8 * n)
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 (14 * n)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem moving_effect (s : Cpu) (n : Nat) (live : s.ms = none)
    (disjoint : ∀ i < n, ∀ j : Fin 8, 8 * n ≤
      ((s.regs.get .rcx + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) - s.regs.get .rdx).toNat) :
    MovedCopy s (execute (movingCopy n) s) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, fun _ _ _ _ => rfl, live, ?_⟩ <;>
      simp [movingCopy, execute]
  | succ n ih =>
    let before := execute (movingCopy n) s
    have old := ih (fun i hi j => (by omega : 8 * n ≤ 8 * (n + 1)).trans (disjoint i (by omega) j))
    have step := moving_word before old.live
    have genuine : before.mem.readSize .q (before.regs.get .rcx) =
        s.mem.readSize .q (s.regs.get .rcx + BitVec.ofNat 64 (8 * n)) := by
      have beginning : before.regs.get .rcx = _ := old.source
      have memory : before.mem = _ := old.memory
      rw [beginning, memory, byteView_read64, writes_byteView, byteView_read64]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ ((by omega : 8 * n ≤ 8 * (n + 1)).trans (disjoint n (by omega) j))
    have shape : execute (movingCopy (n + 1)) s = execute movingWord before := by
      simp only [movingCopy, List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, execute_append, before]
    have src : before.regs.get .rcx = _ := old.source
    have dst : before.regs.get .rdx = _ := old.destination
    have beforePC : before.rip = _ := old.pc
    have beforeMemory : before.mem = _ := old.memory
    rw [shape]
    refine ⟨?_, ?_, ?_, fun r ar cr dr => (step.regs r ar cr dr).trans (old.regs r ar cr dr), step.live, ?_⟩
    · rw [step.memory, genuine, dst, beforeMemory, writes]
      rw [Nat.mul_comm n 8]
    · rw [step.source, src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [step.destination, dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [step.pc, beforePC, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFpPow.X86_64
