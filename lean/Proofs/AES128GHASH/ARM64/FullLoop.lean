import Proofs.AES128GHASH.ARM64.Block
import Proofs.AES128GHASH.ARM64.Control

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded)

def afterGuards (s : Arm64.State) : Arm64.State := runDecoded fullGate (runDecoded emptyGate s)
def runFullCycle (s : Arm64.State) : Arm64.State := runBlock (afterGuards s)

def fullGuardState (s ready : Arm64.State) : Prop :=
  ready.pc = s.pc + 48#64 ∧ ready.mem = s.mem ∧ ready.sp = s.sp ∧ ready.status = s.status ∧
    ∀ r, ready.readReg64 r = s.readReg64 r

theorem full_guards_effect (s : Arm64.State) (full : 16 ≤ (count s).toNat) :
    fullGuardState s (afterGuards s) := by
  have nonzero : s.readReg64 .x3 ≠ 0#64 := by
    intro z
    change 16 ≤ (s.readReg64 .x3).toNat at full
    simp [z] at full
  have skipped : runDecoded emptyGate s = s.setPC (s.pc + 4#64) := by rw [empty_gate_effect, if_neg nonzero]
  let branch := s.setPC (s.pc + 4#64)
  have hit : 16 ≤ (branch.readReg64 .x3).toNat := full
  obtain ⟨moves, mem, sp, status, regs⟩ := full_gate_effect branch
  rw [if_pos hit] at moves
  have jump : (runDecoded fullGate branch).pc = s.pc + 48#64 := by
    rw [moves, show branch.pc = s.pc + 4#64 from rfl, BitVec.add_assoc]
    rfl
  rw [afterGuards, skipped]
  exact ⟨jump, mem, sp, status, regs⟩

attribute [local irreducible] runBlock afterGuards

theorem full_cycle_effect (s : Arm64.State) (full : 16 ≤ (count s).toNat) (constant : hasReduction s)
    (read : readPair s (s.readReg64 .x2)) :
    let out := runFullCycle s
    (rolling out).pack = mul ((rolling s).pack ^^^ (limbsAt s.mem (s.readReg64 .x2)).pack) (key s).pack ∧
    key out = key s ∧ hasReduction out ∧ HeaderFrame s out ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc ∧
    out.readReg64 .x2 = s.readReg64 .x2 + 16#64 ∧ count out = count s - 16#64 := by
  let ready := afterGuards s
  obtain ⟨pc, mem, sp, live, regs⟩ := full_guards_effect s full
  have grants : readPair ready (ready.readReg64 .x2) := by unfold readPair; rw [mem, regs]; exact read
  have reduction : hasReduction ready := (regs (.gpr 15#5)).trans constant
  have sy : rolling ready = rolling s := by
    change Limbs.mk (ready.readReg64 .x4) (ready.readReg64 .x5) =
      Limbs.mk (s.readReg64 .x4) (s.readReg64 .x5)
    rw [regs, regs]
  have sh : key ready = key s := by
    change Limbs.mk (ready.readReg64 .x6) (ready.readReg64 .x7) = Limbs.mk (s.readReg64 .x6) (s.readReg64 .x7)
    rw [regs, regs]
  have countSame : count ready = count s := regs .x3
  have args : HeaderFrame s ready := ⟨regs .x0, regs .x1, regs .lr⟩
  obtain ⟨result, k, rd, frame, m, st, liv, p, source, left⟩ := run_block_effect ready grants reduction
  rw [sy, mem, regs, sh] at result
  exact ⟨result, k.trans sh, rd, args.trans frame, m.trans mem, st.trans sp, liv.trans live,
    p.trans (by rw [pc, BitVec.add_sub_cancel]), source.trans (congrArg (· + 16#64) (regs .x2)),
    left.trans (congrArg (· - 16#64) countSame)⟩

def runFullBlocks (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runFullCycle (runFullBlocks s n)

def fullBlocksValue (m : Arm64.Memory) (base : BitVec 64) (y h : Block) : Nat → Block
  | 0 => y
  | n + 1 => mul (fullBlocksValue m base y h n ^^^
      (limbsAt m (base + BitVec.ofNat 64 (16 * n))).pack) h

structure FullProgress (s out : Arm64.State) (n : Nat) : Prop where
  hash : (rolling out).pack = fullBlocksValue s.mem (s.readReg64 .x2) (rolling s).pack (key s).pack n
  key : key out = key s
  constant : hasReduction out
  args : HeaderFrame s out
  mem : out.mem = s.mem
  sp : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc
  cursor : out.readReg64 .x2 = s.readReg64 .x2 + BitVec.ofNat 64 (16 * n)
  left : (count out).toNat = (count s).toNat - 16 * n

attribute [local irreducible] runFullCycle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem full_blocks_progress (s : Arm64.State) (n : Nat) (enough : 16 * n ≤ (count s).toNat)
    (constant : hasReduction s)
    (read : ∀ i < n, readPair s (s.readReg64 .x2 + BitVec.ofNat 64 (16 * i))) :
    FullProgress s (runFullBlocks s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, constant, ⟨rfl,rfl,rfl⟩, rfl, rfl, rfl, rfl, by simp [runFullBlocks], by simp [runFullBlocks]⟩
  | succ n ih =>
    let before := runFullBlocks s n
    have prior : FullProgress s before n := ih (by omega) (fun i hi => read i (by omega))
    have full : 16 ≤ (count before).toNat := by rw [prior.left]; omega
    have grant : readPair before (before.readReg64 .x2) := by
      unfold readPair
      rw [prior.mem, prior.cursor]
      exact read n (by omega)
    obtain ⟨sum, k, rd, args, mem, sp, live, pc, cursor, left⟩ := full_cycle_effect before full prior.constant grant
    change FullProgress s (runFullCycle before) (n + 1)
    refine ⟨?_, k.trans prior.key, rd, prior.args.trans args, mem.trans prior.mem, sp.trans prior.sp,
      live.trans prior.status, pc.trans prior.pc, ?_, ?_⟩
    · rw [show (rolling (runFullCycle before)).pack = _ from sum, prior.hash, prior.mem, prior.cursor, prior.key]
      rfl
    · rw [show (runFullCycle before).readReg64 .x2 = _ from cursor, prior.cursor, BitVec.add_assoc,
        ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
      congr 2
    · rw [show count (runFullCycle before) = _ from left, BitVec.toNat_sub_of_le, prior.left]
      · simp only [BitVec.toNat_ofNat]
        omega
      · rw [BitVec.le_def]
        exact full

#print axioms full_blocks_progress
end AES128GHASH.ARM64
