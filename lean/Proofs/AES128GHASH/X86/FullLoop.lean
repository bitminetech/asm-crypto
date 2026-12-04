import Proofs.AES128GHASH.X86.Control
import Proofs.AES128GHASH.X86.RunBlock

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

structure TargetAddresses (base : Val) : Prop where
  header : canonical (base + 0x2b#64) = true
  product : canonical (base + 0x87#64) = true
  block : canonical (base + 0x5b#64) = true
  done : canonical (base + 0xd8#64) = true

def guards (s : Cpu) : Cpu := execute fullGate (execute emptyGate s)
def runFullCycle (s : Cpu) : Cpu := runBlock (guards s)

def runFullBlocks (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => runFullCycle (runFullBlocks s n)

def fullBlocksValue (m : Mem) (p : Val) (y h : Block) : Nat → Block
  | 0 => y
  | n + 1 => mul (fullBlocksValue m p y h n ^^^ (limbsAt m (p + BitVec.ofNat 64 (16 * n))).pack) h

structure FullProgress (s out : Cpu) (n : Nat) : Prop where
  hash : (values out.regs).input.pack =
    fullBlocksValue s.mem (s.regs.get .rdx) (values s.regs).input.pack
      (Limbs.mk (s.regs.get .r10) (s.regs.get .r11)).pack n
  frame : ∀ r ∈ loopRegs, out.regs.get r = s.regs.get r
  pc : out.rip = s.rip
  memory : out.mem = s.mem
  live : out.ms = none
  direction : out.flags.df = s.flags.df
  cursor : out.regs.get .rdx = s.regs.get .rdx + BitVec.ofNat 64 (16 * n)
  remaining : (count out).toNat = (count s).toNat - 16 * n

theorem gate_empty_case {base : Val} {s : Cpu} (pc : s.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (live : s.ms = none) (empty : count s = 0#64) :
    (execute emptyGate s).rip = base + 0xd8#64 ∧ GateFrame s (execute emptyGate s) := by
  have target : s.rip + 173#64 = base + 0xd8#64 := by rw [pc, BitVec.add_assoc]; rfl
  have gate := empty_gate_effect s live (by rw [target]; exact targets.done)
  exact ⟨by rw [gate.1, if_pos empty, target], gate.2⟩

theorem gate_continues {base : Val} {s : Cpu} (pc : s.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (live : s.ms = none) (nonempty : count s ≠ 0#64) :
    (execute emptyGate s).rip = base + 0x34#64 ∧ GateFrame s (execute emptyGate s) := by
  have target : s.rip + 173#64 = base + 0xd8#64 := by rw [pc, BitVec.add_assoc]; rfl
  have gate := empty_gate_effect s live (by rw [target]; exact targets.done)
  have shift : s.rip + 9#64 = base + 0x34#64 := by rw [pc, BitVec.add_assoc]; rfl
  exact ⟨by rw [gate.1, if_neg nonempty, shift], gate.2⟩

attribute [local irreducible] execute runBlock

theorem guards_effect {base : Val} {s : Cpu} (pc : s.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (live : s.ms = none) (nonempty : count s ≠ 0#64) :
    let out := guards s
    out.rip = (if 16 ≤ (count s).toNat then base + 0x5b#64 else base + 0x3a#64) ∧
      GateFrame s out := by
  let tested := execute emptyGate s
  let ready := execute fullGate tested
  obtain ⟨testPC, frame⟩ := gate_continues pc targets live nonempty
  have inspect : tested.rip = base + 0x34#64 := testPC
  have target : tested.rip + 39#64 = base + 0x5b#64 := by rw [inspect, BitVec.add_assoc]; rfl
  have fall : tested.rip + 6#64 = base + 0x3a#64 := by rw [inspect, BitVec.add_assoc]; rfl
  obtain ⟨where_, next⟩ := full_gate_effect tested frame.live (by rw [target]; exact targets.block)
  have condition : count tested = count s := congrArg (fun r : Regs => r.get .rcx) frame.regs
  refine ⟨?_, next.regs.trans frame.regs, next.memory.trans frame.memory,
    next.direction.trans frame.direction, next.live⟩
  change ready.rip = _
  rw [show ready.rip = _ from where_, condition, target, fall]

set_option maxRecDepth 8192 in
theorem full_cycle_effect {base : Val} {s : Cpu} (pc : s.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (live : s.ms = none) (full : 16 ≤ (count s).toNat) :
    let out := runFullCycle s
    (values out.regs).input.pack =
      mul ((values s.regs).input.pack ^^^ (sourcePair s).pack)
        (Limbs.mk (s.regs.get .r10) (s.regs.get .r11)).pack ∧ out.rip = s.rip ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
      out.regs.get .rdx = s.regs.get .rdx + 16#64 ∧ out.regs.get .rcx = s.regs.get .rcx - 16#64 ∧
      ∀ r ∈ loopRegs, out.regs.get r = s.regs.get r := by
  let ready := guards s
  have nonempty : count s ≠ 0#64 := by
    intro zero
    have quiet := congrArg BitVec.toNat zero
    change (count s).toNat = 0 at quiet
    omega
  obtain ⟨where_, frame⟩ := guards_effect pc targets live nonempty
  have begin : ready.rip = base + 0x5b#64 := by
    change (guards s).rip = _
    rw [where_, if_pos full]
  have inside : ready.rip + 44#64 = base + 0x87#64 := by rw [begin, BitVec.add_assoc]; rfl
  have home : ready.rip - 48#64 = s.rip := by
    rw [begin, pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have block := run_block_effect ready frame.live (by rw [inside]; exact targets.product)
    (by rw [home, pc]; exact targets.header)
  have source : sourcePair ready = sourcePair s := by unfold sourcePair; rw [frame.regs, frame.memory]
  refine ⟨?_, block.pc.trans home, block.memory.trans frame.memory, block.active,
    block.direction.trans frame.direction, ?_, ?_, ?_⟩
  · change (values (runBlock ready).regs).input.pack = _
    rw [block.hash, frame.regs, source]
  · change (runBlock ready).regs.get .rdx = _
    rw [block.cursor, frame.regs]
  · change (runBlock ready).regs.get .rcx = _
    rw [block.left, frame.regs]
  · intro reg held
    exact (block.regs reg held).trans (congrArg (fun r : Regs => r.get reg) frame.regs)

attribute [local irreducible] runFullCycle

private theorem progress_step (s mid out : Cpu) (n : Nat) (previous : FullProgress s mid n)
    (enough : 16 ≤ (count mid).toNat)
    (cycle :
      (values out.regs).input.pack =
        mul ((values mid.regs).input.pack ^^^ (sourcePair mid).pack)
          (Limbs.mk (mid.regs.get .r10) (mid.regs.get .r11)).pack ∧ out.rip = mid.rip ∧
        out.mem = mid.mem ∧ out.ms = none ∧ out.flags.df = mid.flags.df ∧
        out.regs.get .rdx = mid.regs.get .rdx + 16#64 ∧ out.regs.get .rcx = mid.regs.get .rcx - 16#64 ∧
        ∀ r ∈ loopRegs, out.regs.get r = mid.regs.get r) :
    FullProgress s out (n + 1) := by
  obtain ⟨hash, nextPc, memory, active, direction, ptr, rest, regs⟩ := cycle
  refine ⟨?_, fun r h => (regs r h).trans (previous.frame r h), nextPc.trans previous.pc,
    memory.trans previous.memory, active, direction.trans previous.direction, ?_, ?_⟩
  · change (values out.regs).input.pack = _
    rw [hash, previous.hash, previous.frame .r10 (by simp [loopRegs]), previous.frame .r11 (by simp [loopRegs])]
    unfold sourcePair
    rw [previous.memory, previous.cursor, fullBlocksValue]
  · change out.regs.get .rdx = _
    rw [ptr, previous.cursor, BitVec.add_assoc]
    have index : 16 * (n + 1) = 16 * n + 16 := by omega
    rw [index, BitVec.ofNat_add]
  · have countOut : count out = count mid - 16#64 := rest
    have below : 16#64 ≤ count mid := by
      rw [BitVec.le_def]
      exact enough
    rw [countOut, BitVec.toNat_sub_of_le below, previous.remaining]
    change (count s).toNat - 16 * n - 16 = _
    omega

theorem full_blocks_progress {base : Val} {s : Cpu} (pc : s.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (live : s.ms = none) (n : Nat) (fit : 16 * n ≤ (count s).toNat) :
    FullProgress s (runFullBlocks s n) n := by
  induction n with
  | zero =>
    exact ⟨rfl, fun _ _ => rfl, rfl, rfl, live, rfl,
      by simp [runFullBlocks], by simp [runFullBlocks]⟩
  | succ n ih =>
    let mid := runFullBlocks s n
    have previous : FullProgress s mid n := ih (by omega)
    have enough : 16 ≤ (count mid).toNat := by rw [previous.remaining]; omega
    exact progress_step s mid (runFullCycle mid) n previous enough
      (full_cycle_effect (previous.pc.trans pc) targets previous.live enough)

#print axioms full_blocks_progress
end AES128GHASH.X86_64
