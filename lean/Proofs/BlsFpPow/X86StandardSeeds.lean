import Proofs.BlsFpPow.X86StandardSeedReplay

namespace Crypto.BlsFpPow.X86_64.Standard

open Crypto.BlsFpPow.X86_64 (localStack movingCopy)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (writes publicEvents)
open Crypto.Poly1305.X86_64 (DataGrants)

theorem one_pointer_grants (accelerated : Bool) (a : Authority) (s : Cpu) (off size : Nat) :
    DataGrants a (onePointers accelerated off size) s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem input_pointer_grants (a : Authority) (s : Cpu) :
    DataGrants a inputPointers s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩


def oneSeed (accelerated : Bool) (s : Cpu) : Cpu := execute staticCopy (execute (onePointers accelerated 23 48) s)
def baseSeed (s : Cpu) : Cpu := execute (movingCopy 6) (execute inputPointers s)

structure Seeded (s t : Cpu) (src dst : Region) (length : Val) : Prop where
  memory : t.mem = writes s.mem dst.base (fun i => s.mem.readSize .q (src.base + BitVec.ofNat 64 (8 * i))) 6
  active : t.ms = none
  pc : t.rip = s.rip + length
  held : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

def oneSeedEvents (accelerated : Bool) (s : Cpu) : List Event :=
  publicEvents (onePointers accelerated 23 48) s ++ publicEvents staticCopy (execute (onePointers accelerated 23 48) s)

theorem seed_one_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 23#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (oneSeedEvents accelerated s) (oneSeed accelerated s) ∧
      Seeded s (oneSeed accelerated s) (oneArea accelerated base) (slot c.cpu 1) 58#64 := by
  let mid := execute (onePointers accelerated 23 48) s
  have setup : CopyPointers s mid (oneArea accelerated base).base (s.regs.get .rsp + 48#64) 12 :=
    one_pointer_effect s accelerated base 23 48 live pc
  have next : mid.rip = base + BitVec.ofNat 64 35 := by
    rw [setup.pc, pc, BitVec.add_assoc]
    rfl
  have dst : mid.regs.get .rdx = (slot c.cpu 1).base := by
    rw [setup.destination, stack, slot_address]
    rfl
  have before := replay_fragment_events (seed_copy_sites accelerated).1 pc code c.wrapperRights
    (one_pointer_grants accelerated c.authority s 23 48) setup.active
  have separate : (oneArea accelerated base).Disjoint (slot c.cpu 1) :=
    fun p h => c.stackOne p ⟨slot_in_frame c 1 h.2, h.1⟩
  obtain ⟨after, result⟩ := copy_static_region_exact (seed_copy_sites accelerated).2.1 next
    (before.keeps_code c.wrapperRights code) c.wrapperRights
    (oneArea accelerated base) (slot c.cpu 1) rfl rfl c.one.extent (slot_valid c 1) separate
    c.one.read (fun p h => c.stackWrite p (slot_in_frame c 1 h)) setup.active setup.source dst
  refine ⟨before.append after, ⟨?_, result.active, ?_, ?_⟩⟩
  · change (oneSeed accelerated s).mem = _
    rw [oneSeed, result.memory, setup.memory]
  · rw [oneSeed, result.pc, setup.pc, BitVec.add_assoc]
    rfl
  · intro r ar cr dr
    exact (result.preserved r ar cr dr).trans (setup.other r cr dr)

theorem seed_one {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 23#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (code : loaded (instructions accelerated) base s) :
    (∃ events, WrapperReplay accelerated base c.authority s events (oneSeed accelerated s)) ∧
      Seeded s (oneSeed accelerated s) (oneArea accelerated base) (slot c.cpu 1) 58#64 := by
  obtain ⟨run, result⟩ := seed_one_exact c s live pc stack code
  exact ⟨⟨_, run⟩, result⟩

def baseSeedEvents (s : Cpu) : List Event :=
  publicEvents inputPointers s ++ publicEvents (movingCopy 6) (execute inputPointers s)

theorem seed_base_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 81#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (input : s.regs.get .rdi = (baseArea c.cpu).base)
    (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (baseSeedEvents s) (baseSeed s) ∧
      Seeded s (baseSeed s) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  let mid := execute inputPointers s
  have setup := input_pointer_effect s live
  have next : mid.rip = base + BitVec.ofNat 64 89 := by
    rw [setup.pc, pc, BitVec.add_assoc]
    rfl
  have dst : mid.regs.get .rdx = (slot c.cpu 2).base := by
    rw [setup.destination, stack, slot_address]
    rfl
  have before := replay_fragment_events (seed_copy_sites accelerated).2.2.1 pc code c.wrapperRights
    (input_pointer_grants c.authority s) setup.active
  have separate : (baseArea c.cpu).Disjoint (slot c.cpu 2) :=
    fun p h => c.stackInput p ⟨slot_in_frame c 2 h.2, h.1⟩
  obtain ⟨after, result⟩ := copy_moving_region_exact (seed_copy_sites accelerated).2.2.2.1 next
    (before.keeps_code c.wrapperRights code) c.wrapperRights
    (baseArea c.cpu) (slot c.cpu 2) rfl rfl c.input.extent (slot_valid c 2) separate
    c.input.read (fun p h => c.stackWrite p (slot_in_frame c 2 h)) setup.active (setup.source.trans input) dst
  refine ⟨before.append after, ⟨?_, result.active, ?_, ?_⟩⟩
  · change (baseSeed s).mem = _
    rw [baseSeed, result.memory, setup.memory]
  · rw [baseSeed, result.pc, setup.pc, BitVec.add_assoc]
    rfl
  · intro r ar cr dr
    exact (result.preserved r ar cr dr).trans (setup.other r cr dr)

theorem seed_base {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 81#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (input : s.regs.get .rdi = (baseArea c.cpu).base)
    (code : loaded (instructions accelerated) base s) :
    (∃ events, WrapperReplay accelerated base c.authority s events (baseSeed s)) ∧
      Seeded s (baseSeed s) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  obtain ⟨run, result⟩ := seed_base_exact c s live pc stack input code
  exact ⟨⟨_, run⟩, result⟩

def seeded (accelerated : Bool) (s : Cpu) : Cpu := baseSeed (oneSeed accelerated (captureState s))

def seedEvents (accelerated : Bool) (s : Cpu) : List Event :=
  (publicEvents capture s ++ oneSeedEvents accelerated (captureState s)) ++ baseSeedEvents (oneSeed accelerated (captureState s))

theorem seed_prefix_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    WrapperReplay accelerated base c.authority c.cpu (seedEvents accelerated c.cpu) (seeded accelerated c.cpu) ∧
      (seeded accelerated c.cpu).rip = base + 173#64 ∧ (seeded accelerated c.cpu).ms = none ∧
      (seeded accelerated c.cpu).regs.get .rsp = localStack c.cpu ∧
      (seeded accelerated c.cpu).regs.get .rbx = (outputArea c.cpu).base ∧
      (seeded accelerated c.cpu).regs.get .rbp = (exponentArea c.cpu).base ∧
      Seeded (captureState c.cpu) (oneSeed accelerated (captureState c.cpu)) (oneArea accelerated base) (slot c.cpu 1) 58#64 ∧
      Seeded (oneSeed accelerated (captureState c.cpu)) (seeded accelerated c.cpu) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  let start := captureState c.cpu
  let first := oneSeed accelerated start
  have entry := (capture_effect c.cpu c.active).2
  have atOne : start.rip = base + 23#64 := entry.pc.trans (by rw [c.pc])
  have captureRun := capture_replay_exact c
  obtain ⟨constants, one⟩ := seed_one_exact c start entry.active atOne entry.stack
    (captureRun.keeps_code c.wrapperRights c.image)
  have atBase : first.rip = base + 81#64 := by rw [one.pc, atOne, BitVec.add_assoc]; rfl
  have firstStack : first.regs.get .rsp = localStack c.cpu :=
    (one.held .rsp (by decide) (by decide) (by decide)).trans entry.stack
  have firstArg : first.regs.get .rdi = (baseArea c.cpu).base :=
    (one.held .rdi (by decide) (by decide) (by decide)).trans entry.source
  have before := captureRun.append constants
  obtain ⟨input, second⟩ := seed_base_exact c first one.active atBase firstStack firstArg
    (before.keeps_code c.wrapperRights c.image)
  have held (r : GPR) (ar : r ≠ .rax) (cr : r ≠ .rcx) (dr : r ≠ .rdx) :
      (seeded accelerated c.cpu).regs.get r = start.regs.get r :=
    (second.held r ar cr dr).trans (one.held r ar cr dr)
  refine ⟨before.append input, ?_, second.active,
    (held .rsp (by decide) (by decide) (by decide)).trans entry.stack,
    (held .rbx (by decide) (by decide) (by decide)).trans entry.destination,
    (held .rbp (by decide) (by decide) (by decide)).trans entry.exponent, one, second⟩
  rw [seeded, second.pc, atBase, BitVec.add_assoc]
  rfl

theorem seed_prefix {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    ∃ events, WrapperReplay accelerated base c.authority c.cpu events (seeded accelerated c.cpu) ∧
      (seeded accelerated c.cpu).rip = base + 173#64 ∧ (seeded accelerated c.cpu).ms = none ∧
      (seeded accelerated c.cpu).regs.get .rsp = localStack c.cpu ∧
      (seeded accelerated c.cpu).regs.get .rbx = (outputArea c.cpu).base ∧
      (seeded accelerated c.cpu).regs.get .rbp = (exponentArea c.cpu).base ∧
      Seeded (captureState c.cpu) (oneSeed accelerated (captureState c.cpu)) (oneArea accelerated base) (slot c.cpu 1) 58#64 ∧
      Seeded (oneSeed accelerated (captureState c.cpu)) (seeded accelerated c.cpu) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  obtain ⟨run, correct⟩ := seed_prefix_exact c
  exact ⟨_, run, correct⟩

end Crypto.BlsFpPow.X86_64.Standard
