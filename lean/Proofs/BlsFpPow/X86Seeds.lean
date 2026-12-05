import Proofs.BlsFpPow.X86SeedReplay

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (writes publicEvents)

def oneSeed (s : Cpu) : Cpu := execute staticCopy (execute (onePointers 23 48) s)
def baseSeed (s : Cpu) : Cpu := execute (movingCopy 6) (execute inputPointers s)

structure Seeded (s t : Cpu) (src dst : Region) (length : Val) : Prop where
  memory : t.mem = writes s.mem dst.base (fun i => s.mem.readSize .q (src.base + BitVec.ofNat 64 (8 * i))) 6
  active : t.ms = none
  pc : t.rip = s.rip + length
  held : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

def oneSeedEvents (s : Cpu) : List Event :=
  publicEvents (onePointers 23 48) s ++ publicEvents staticCopy (execute (onePointers 23 48) s)

theorem seed_one_exact {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 23#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (code : loaded x86Instructions base s) :
    WrapperReplay base c.authority s (oneSeedEvents s) (oneSeed s) ∧
      Seeded s (oneSeed s) (oneArea base) (slot c.cpu 1) 58#64 := by
  let mid := execute (onePointers 23 48) s
  have setup : CopyPointers s mid (oneArea base).base (s.regs.get .rsp + 48#64) 12 :=
    one_pointer_effect s base 23 48 live pc (by decide)
  have next : mid.rip = base + BitVec.ofNat 64 35 := by
    rw [setup.pc, pc, BitVec.add_assoc]
    rfl
  have dst : mid.regs.get .rdx = (slot c.cpu 1).base := by
    rw [setup.destination, stack, slot_address]
    rfl
  have before := replay_fragment_events copy_sites.1 pc code c.wrapperRights
    (one_pointer_grants c.authority s 23 48) setup.active
  have separate : (oneArea base).Disjoint (slot c.cpu 1) :=
    fun p h => c.stackOne p ⟨slot_in_frame c 1 h.2, h.1⟩
  obtain ⟨after, result⟩ := copy_static_region_exact copy_sites.2.1 next
    (before.keeps_code c.wrapperRights code) c.wrapperRights
    (oneArea base) (slot c.cpu 1) rfl rfl c.one.extent (slot_valid c 1) separate
    c.one.read (fun p h => c.stackWrite p (slot_in_frame c 1 h)) setup.active setup.source dst
  refine ⟨before.append after, ⟨?_, result.active, ?_, ?_⟩⟩
  · change (oneSeed s).mem = _
    rw [oneSeed, result.memory, setup.memory]
  · rw [oneSeed, result.pc, setup.pc, BitVec.add_assoc]
    rfl
  · intro r ar cr dr
    exact (result.preserved r ar cr dr).trans (setup.other r cr dr)

theorem seed_one {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 23#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (code : loaded x86Instructions base s) :
    (∃ events, WrapperReplay base c.authority s events (oneSeed s)) ∧
      Seeded s (oneSeed s) (oneArea base) (slot c.cpu 1) 58#64 := by
  obtain ⟨run, result⟩ := seed_one_exact c s live pc stack code
  exact ⟨⟨_, run⟩, result⟩

def baseSeedEvents (s : Cpu) : List Event :=
  publicEvents inputPointers s ++ publicEvents (movingCopy 6) (execute inputPointers s)

theorem seed_base_exact {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 81#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (input : s.regs.get .rsi = (baseArea c.cpu).base)
    (code : loaded x86Instructions base s) :
    WrapperReplay base c.authority s (baseSeedEvents s) (baseSeed s) ∧
      Seeded s (baseSeed s) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  let mid := execute inputPointers s
  have setup := input_pointer_effect s live
  have next : mid.rip = base + BitVec.ofNat 64 89 := by
    rw [setup.pc, pc, BitVec.add_assoc]
    rfl
  have dst : mid.regs.get .rdx = (slot c.cpu 2).base := by
    rw [setup.destination, stack, slot_address]
    rfl
  have before := replay_fragment_events copy_sites.2.2.1 pc code c.wrapperRights
    (input_pointer_grants c.authority s) setup.active
  have separate : (baseArea c.cpu).Disjoint (slot c.cpu 2) :=
    fun p h => c.stackInput p ⟨slot_in_frame c 2 h.2, h.1⟩
  obtain ⟨after, result⟩ := copy_moving_region_exact copy_sites.2.2.2.1 next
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

theorem seed_base {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 81#64) (stack : s.regs.get .rsp = localStack c.cpu)
    (input : s.regs.get .rsi = (baseArea c.cpu).base)
    (code : loaded x86Instructions base s) :
    (∃ events, WrapperReplay base c.authority s events (baseSeed s)) ∧
      Seeded s (baseSeed s) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  obtain ⟨run, result⟩ := seed_base_exact c s live pc stack input code
  exact ⟨⟨_, run⟩, result⟩

def seeded (s : Cpu) : Cpu := baseSeed (oneSeed (captureState s))

def seedEvents (s : Cpu) : List Event :=
  (publicEvents capture s ++ oneSeedEvents (captureState s)) ++ baseSeedEvents (oneSeed (captureState s))

theorem seed_prefix_exact {base : Val} (c : Invocation base) :
    WrapperReplay base c.authority c.cpu (seedEvents c.cpu) (seeded c.cpu) ∧
      (seeded c.cpu).rip = base + 173#64 ∧ (seeded c.cpu).ms = none ∧
      (seeded c.cpu).regs.get .rsp = localStack c.cpu ∧
      (seeded c.cpu).regs.get .rbx = (outputArea c.cpu).base ∧
      (seeded c.cpu).regs.get .rbp = (exponentArea c.cpu).base ∧
      Seeded (captureState c.cpu) (oneSeed (captureState c.cpu)) (oneArea base) (slot c.cpu 1) 58#64 ∧
      Seeded (oneSeed (captureState c.cpu)) (seeded c.cpu) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  let start := captureState c.cpu
  let first := oneSeed start
  have entry := (capture_effect c.cpu c.active).2
  have atOne : start.rip = base + 23#64 := entry.pc.trans (by rw [c.pc])
  have captureRun := capture_replay_exact c
  obtain ⟨constants, one⟩ := seed_one_exact c start entry.active atOne entry.stack
    (captureRun.keeps_code c.wrapperRights c.image)
  have atBase : first.rip = base + 81#64 := by rw [one.pc, atOne, BitVec.add_assoc]; rfl
  have firstStack : first.regs.get .rsp = localStack c.cpu :=
    (one.held .rsp (by decide) (by decide) (by decide)).trans entry.stack
  have firstArg : first.regs.get .rsi = (baseArea c.cpu).base :=
    (one.held .rsi (by decide) (by decide) (by decide)).trans entry.source
  have before := captureRun.append constants
  obtain ⟨input, second⟩ := seed_base_exact c first one.active atBase firstStack firstArg
    (before.keeps_code c.wrapperRights c.image)
  have held (r : GPR) (ar : r ≠ .rax) (cr : r ≠ .rcx) (dr : r ≠ .rdx) :
      (seeded c.cpu).regs.get r = start.regs.get r :=
    (second.held r ar cr dr).trans (one.held r ar cr dr)
  refine ⟨before.append input, ?_, second.active,
    (held .rsp (by decide) (by decide) (by decide)).trans entry.stack,
    (held .rbx (by decide) (by decide) (by decide)).trans entry.destination,
    (held .rbp (by decide) (by decide) (by decide)).trans entry.exponent, one, second⟩
  rw [seeded, second.pc, atBase, BitVec.add_assoc]
  rfl

theorem seed_prefix {base : Val} (c : Invocation base) :
    ∃ events, WrapperReplay base c.authority c.cpu events (seeded c.cpu) ∧
      (seeded c.cpu).rip = base + 173#64 ∧ (seeded c.cpu).ms = none ∧
      (seeded c.cpu).regs.get .rsp = localStack c.cpu ∧
      (seeded c.cpu).regs.get .rbx = (outputArea c.cpu).base ∧
      (seeded c.cpu).regs.get .rbp = (exponentArea c.cpu).base ∧
      Seeded (captureState c.cpu) (oneSeed (captureState c.cpu)) (oneArea base) (slot c.cpu 1) 58#64 ∧
      Seeded (oneSeed (captureState c.cpu)) (seeded c.cpu) (baseArea c.cpu) (slot c.cpu 2) 92#64 := by
  obtain ⟨run, correct⟩ := seed_prefix_exact c
  exact ⟨_, run, correct⟩

end Crypto.BlsFpPow.X86_64
