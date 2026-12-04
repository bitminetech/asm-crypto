import Proofs.AES128GHASH.X86.Reference
import Proofs.AES128GHASH.X86.Tail

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def runTailCycle (s : Cpu) (length : Nat) : Cpu := runBlock (padTail (guards s) length)

structure TailCycle (s out : Cpu) (length : Nat) : Prop where
  hash : (values out.regs).input.pack =
    mul ((values s.regs).input.pack ^^^ blockOfBytes (fun i =>
      if i.val < length then bytesAt s.mem (s.regs.get .rdx) i.val else 0))
      (Limbs.mk (s.regs.get .r10) (s.regs.get .r11)).pack
  pc : out.rip = s.rip
  count : AES128GHASH.X86_64.count out = 0#64
  live : out.ms = none
  df : out.flags.df = s.flags.df
  frame : ∀ p, 16 ≤ (p - s.regs.get .rsp).toNat → out.mem.read p = s.mem.read p
  regs : ∀ r ∈ loopRegs, out.regs.get r = s.regs.get r

attribute [local irreducible] runBlock padTail guards

set_option maxRecDepth 8192 in
theorem tail_cycle_effect {base : Val} {s : Cpu} (pc : s.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false)
    (length : Nat) (size : count s = BitVec.ofNat 64 length) (nonzero : 0 < length) (fits : length < 16)
    (apart : ∀ i < length, 16 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    TailCycle s (runTailCycle s length) length := by
  let gated := guards s
  let ready := padTail gated length
  have numeric : (count s).toNat = length := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have nonempty : count s ≠ 0#64 := by
    intro zero
    have narrowed := congrArg BitVec.toNat zero
    change (count s).toNat = 0 at narrowed
    omega
  obtain ⟨gatePC, stable⟩ := guards_effect pc targets live nonempty
  have gateAt : gated.rip = base + 0x3a#64 := by
    rw [show gated.rip = _ from gatePC, numeric, if_neg (by omega)]
  have countStable : count gated = count s := congrArg (fun regs : Regs => regs.get .rcx) stable.regs
  have padded : Padded gated ready length :=
    pad_tail_effect gated stable.live (stable.direction.trans df) length fits (countStable.trans size)
      (fun i fit => by rw [show gated.regs = _ from stable.regs]; exact apart i fit)
  have begins : ready.rip = base + 0x5b#64 := by
    rw [padded.pc, gateAt, BitVec.add_assoc]
    rfl
  have inner : ready.rip + 44#64 = base + 0x87#64 := by rw [begins, BitVec.add_assoc]; rfl
  have home : ready.rip - 48#64 = s.rip := by
    rw [begins, pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have block := run_block_effect ready padded.live (by rw [inner]; exact targets.product)
    (by rw [home, pc]; exact targets.header)
  have regs (r : GPR) (kept : r ∉ [GPR.rdx, .rcx, .rsi, .rdi]) :
      ready.regs.get r = s.regs.get r :=
    (padded.regs r kept).trans (congrArg (fun values : Regs => values.get r) stable.regs)
  have rolling : (values ready.regs).input = (values s.regs).input := by
    change Limbs.mk (ready.regs.get .r8) (ready.regs.get .r9) = _
    rw [regs .r8 (by simp), regs .r9 (by simp)]
    rfl
  have data : (sourcePair ready).pack =
      blockOfBytes (fun i => if i.val < length then bytesAt s.mem (s.regs.get .rdx) i.val else 0) := by
    unfold sourcePair
    rw [padded.source, limbsAt_bytes]
    congr 1
    funext i
    unfold bytesAt
    rw [padded.scratch _ i.isLt, stable.memory, stable.regs]
    split <;> rfl
  refine ⟨?_, block.pc.trans home, ?_, block.active,
    block.direction.trans (padded.df.trans stable.direction), ?_, ?_⟩
  · change (values (runBlock ready).regs).input.pack = _
    rw [block.hash, rolling, data, regs .r10 (by simp), regs .r11 (by simp)]
  · change (runBlock ready).regs.get .rcx = 0#64
    rw [block.left, padded.count, BitVec.sub_self]
  · intro p outside
    have original : ready.mem.read p = gated.mem.read p := padded.frame p (by rw [stable.regs]; exact outside)
    exact (congrArg (fun m : Mem => m.read p) block.memory).trans
      (original.trans (congrArg (fun m : Mem => m.read p) stable.memory))
  · intro r saved
    have safe : r ∉ [GPR.rdx, .rcx, .rsi, .rdi] := by
      simp only [loopRegs, List.mem_cons, List.not_mem_nil] at saved
      rcases saved with rfl | rfl | rfl | rfl | absurd <;> simp_all
    exact (block.regs r saved).trans (regs r safe)

def runBody (s : Cpu) : Cpu :=
  let length := (count s).toNat
  let complete := runFullBlocks s (length / 16)
  if length % 16 = 0 then complete else runTailCycle complete (length % 16)

def bodyReference (s : Cpu) : Block :=
  ethUpdate (values s.regs).input.pack (Limbs.mk (s.regs.get .r10) (s.regs.get .r11)).pack
    (message s.mem (s.regs.get .rdx) (count s).toNat)

structure BodyResult (s out : Cpu) : Prop where
  hash : (values out.regs).input.pack = bodyReference s
  pc : out.rip = s.rip
  count : AES128GHASH.X86_64.count out = 0#64
  live : out.ms = none
  df : out.flags.df = s.flags.df
  frame : ∀ p, 16 ≤ (p - s.regs.get .rsp).toNat → out.mem.read p = s.mem.read p
  regs : ∀ r ∈ loopRegs, out.regs.get r = s.regs.get r

attribute [local irreducible] runFullBlocks runTailCycle

set_option maxRecDepth 8192 in
theorem run_body_effect {base : Val} {s : Cpu} (pc : s.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false)
    (apart : ∀ i < (count s).toNat, 16 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    BodyResult s (runBody s) := by
  let size := (count s).toNat
  let n := size / 16
  let rem := size % 16
  let complete := runFullBlocks s n
  have balance : size = 16 * n + rem := by dsimp [n, rem]; omega
  have fits : 16 * n ≤ (count s).toNat := by change 16 * n ≤ size; omega
  have progress : FullProgress s complete n := full_blocks_progress pc targets live n fits
  have left : (count complete).toNat = rem := by
    have h := progress.remaining
    change (count complete).toNat = size - 16 * n at h
    omega
  let key := (Limbs.mk (s.regs.get .r10) (s.regs.get .r11)).pack
  let acc := fullBlocksValue s.mem (s.regs.get .rdx) (values s.regs).input.pack key n
  have answer : bodyReference s =
      if rem = 0 then acc else mul (acc ^^^ ethPaddedBlock (message s.mem (s.regs.get .rdx) size) (16 * n)) key :=
    reference_split s.mem (s.regs.get .rdx) size (values s.regs).input.pack key
  have previous : (values complete.regs).input.pack = acc := progress.hash
  by_cases done : rem = 0
  · have same : runBody s = complete := by unfold runBody; change (if rem = 0 then complete else _) = _; rw [if_pos done]
    rw [same]
    refine ⟨?_, progress.pc, BitVec.eq_of_toNat_eq (left.trans done), progress.live, progress.direction,
      fun p _ => congrArg (fun m : Mem => m.read p) progress.memory, progress.frame⟩
    rw [answer, if_pos done, previous]
  · have short : rem < 16 := Nat.mod_lt _ (by decide)
    have countLeft : count complete = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq
      rw [left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have separated : ∀ i < rem, 16 ≤ (complete.regs.get .rdx + BitVec.ofNat 64 i - complete.regs.get .rsp).toNat := by
      intro i within
      rw [progress.cursor, progress.frame .rsp (by simp [loopRegs]), BitVec.add_assoc, ← BitVec.ofNat_add]
      apply apart
      change 16 * n + i < size
      omega
    have last := tail_cycle_effect (progress.pc.trans pc) targets progress.live (progress.direction.trans df)
      rem countLeft (by omega) short separated
    have since : runBody s = runTailCycle complete rem := by
      unfold runBody
      change (if rem = 0 then complete else _) = _
      rw [if_neg done]
    have referenceTail : blockOfBytes (fun i => if i.val < rem then bytesAt complete.mem (complete.regs.get .rdx) i.val else 0)
        = ethPaddedBlock (message s.mem (s.regs.get .rdx) size) (16 * n) := by
      -- The addressed bytes are the last suffix of the original message.
      rw [progress.memory, progress.cursor]
      unfold blockOfBytes ethPaddedBlock paddedBytes
      congr 2
      apply List.ext_getElem
      · simp
      intro i hi hj
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, bytesAt]
      by_cases within : i < rem
      · have valid : 16 * n + i < (message s.mem (s.regs.get .rdx) size).size := by rw [message_size, balance]; omega
        rw [if_pos within, getElem?_pos (message s.mem (s.regs.get .rdx) size) (16 * n + i) valid,
          Option.getD_some, message_byte]
        unfold bytesAt
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      · have invalid : ¬16 * n + i < (message s.mem (s.regs.get .rdx) size).size := by rw [message_size, balance]; omega
        rw [if_neg within, getElem?_neg (message s.mem (s.regs.get .rdx) size) (16 * n + i) invalid, Option.getD_none]
    rw [since]
    refine ⟨?_, last.pc.trans progress.pc, last.count, last.live, last.df.trans progress.direction, ?_, ?_⟩
    · rw [last.hash, answer, if_neg done, referenceTail, previous,
        progress.frame .r10 (by simp [loopRegs]), progress.frame .r11 (by simp [loopRegs])]
    · intro p outside
      have stable := last.frame p (by rw [progress.frame .rsp (by simp [loopRegs])]; exact outside)
      exact stable.trans (congrArg (fun m : Mem => m.read p) progress.memory)
    · intro r kept
      exact (last.regs r kept).trans (progress.frame r kept)

#print axioms run_body_effect
end AES128GHASH.X86_64
