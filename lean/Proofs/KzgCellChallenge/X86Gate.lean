import Proofs.KzgCellChallenge.X86Entry

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.CellChallenge.X86_64.Guard

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.Challenge.X86_64 (move_q lea_q)
open Qualified (checkOps shortOps required)

variable {base : Val} {image : Image}

theorem Entry.saved (c : Entry base) (i : Fin 6) :
    (guarded c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  let s := c.cpu
  let t := X86.run (checkOps.take 7) s
  have part : guarded c.cpu = X86.run (checkOps.drop 7) t := by unfold guarded; rfl
  have init := Qualified.computed s c.live
  have ok : t.ms = none := init.2.2.2.2.1
  have keep : ∀ r, r ≠ GPR.rax → r ≠ GPR.rcx → t.regs.get r = c.cpu.regs.get r := init.2.2.2.2.2.1
  have kept (regs : Regs) (a b d e : Val) : ((((regs.set .rax a).set .rdi b).set .rdx d).set .rsi e).get
      (savedReg i) = regs.get (savedReg i) := by
    rcases i with ⟨i, hi⟩
    interval_cases i <;> rfl
  have avoids : ∀ j : Fin 6, savedReg j ≠ .rax ∧ savedReg j ≠ .rcx := by decide +kernel
  rw [part]
  simp only [checkOps, List.drop_succ_cons, List.drop_zero, X86.run, List.foldl_cons, List.foldl_nil]
  rw [Qualified.compare t ok, move_q _ .rax .rdi _ (by exact ok), move_q _ .rdi .rdx _ (by exact ok),
    lea_q _ _ _ _ _ (by exact ok), move_q _ _ _ _ (by exact ok)]
  simp [step, Cpu.stopped, ok, Cpu.setRipChecked, Cpu.setRip]
  all_goals
    repeat' split
    all_goals exact (kept _ _ _ _ _).trans (keep _ (avoids i).1 (avoids i).2)

structure Entry.Rights (c : Entry base) (scope : BorrowScope) : Prop where
  grants : ScopedAuthority scope c.authority
  held : ∀ i < byteLength prefixBytes, scope.protected (base + BitVec.ofNat 64 i)

theorem Entry.schedule {c : Entry base} {scope : BorrowScope} (r : c.Rights scope)
    (env : Crypto.X86_64.Environment scope) {events : List Event} {out : Cpu}
    (path : LinkedReplay (prefixFamily base) c.authority c.cpu events out) :
    ∃ m, LinkedSchedule (prefixFamily base) c.authority env 0 c.cpu events {out with mem := m} ∧
      KeepsBorrowed scope out.mem.read m.read ∧ ∀ e ∈ events, CallAccess scope (eventAccess e) := by
  have held (u : Unit) (i : Nat) (hi : i < byteLength ((prefixFamily base).bytes u)) :
      scope.protected ((prefixFamily base).address u + BitVec.ofNat 64 i) := r.held i hi
  obtain ⟨m, ran, same⟩ := path.scheduled env r.grants held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at ran
  exact ⟨m, ran, same, path.borrowed_accesses r.grants⟩

def shortShared (c : Entry base) : List Region :=
  c.request.shared ++ [⟨base, 64⟩, ⟨c.cpu.regs.get .rsi, c.extent⟩, ⟨c.cpu.regs.get .rdx, 32⟩, returnSlot c.cpu]

def shortScope (c : Entry base) : BorrowScope where
  shared p := ∃ r ∈ shortShared c, r.Contains p
  exclusive _ := False

structure Short (base : Val) extends Entry base where
  small : extent < toEntry.need
  rights : toEntry.Rights (shortScope toEntry)

structure Short.Result (c : Short base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 1#64
  insufficient : c.extent < scratchBytes c.args.commitments.size c.args.entries.size
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (shortScope c.toEntry).protected p → out.mem.read p = c.cpu.mem.read p

def Short.events (c : Short base) := c.head ++ eventsFor shortOps (guarded c.cpu)

abbrev Short.Environment (c : Short base) := Crypto.X86_64.Environment (shortScope c.toEntry)

def Short.Execution (c : Short base) (env : c.Environment) (trace : List Event) (out : Cpu) :=
  LinkedSchedule (prefixFamily base) c.authority env 0 c.cpu trace out

theorem Short.pc_next (c : Short base) : (guarded c.cpu).rip = base + 46#64 := by
  rw [c.ready.pc, c.threshold, c.headerValue, if_neg (Nat.not_le.mpr c.small), c.pc]

theorem Short.run (c : Short base) (env : c.Environment) :
    ∃ out, c.Execution env c.events out ∧ c.events.length = 15 ∧ c.Result out ∧
      ∀ e ∈ c.events, CallAccess (shortScope c.toEntry) (eventAccess e) := by
  have h := c.ready
  have ready := tail_ready c.text c.pc_next h.live (by rw [h.stack]; exact c.linkage)
  have front := c.prefix.1
  obtain ⟨_, tail, count, rfl⟩ := replay_sequence sites.2 c.pc_next c.text (front.keeps_code c.text c.code) ready
  have path := front.append tail
  obtain ⟨m, ran, same, allowed⟩ := c.toEntry.schedule c.rights env path
  have result := Qualified.short_result (guarded c.cpu) h.live (by rw [h.memory, h.stack]; exact c.returnCanonical)
  refine ⟨_, ran, ?_, ⟨?_, c.small, ?_, ?_, ?_, ?_, path.keeps_platform, ?_⟩, allowed⟩
  · rw [events, List.length_append, count, c.prefix.2]; rfl
  · simp (config := {decide := true}) [result, Regs.get_set_ne, Regs.get_set_same]
  · simp only [result, h.memory, h.stack]
  · simp [result, Regs.get_set_same, h.stack]
  · simp only [result, h.live]
  · intro i
    have avoid : ∀ j : Fin 6, savedReg j ≠ .rax ∧ savedReg j ≠ .rsp := by decide +kernel
    obtain ⟨a,b⟩ := avoid i
    simp [result, Regs.get_set_ne, a, b, Ne.symm a, Ne.symm b, c.saved]
  · intro p hp
    apply (same p hp).trans
    rw [result]; exact congrArg (fun m : Mem => m.read p) h.memory

#print axioms Short.run
end Crypto.Kzg.CellChallenge.X86_64.Guard
