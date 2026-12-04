import Proofs.AES128GHASH.ARM64.FullLoop
import Proofs.AES128GHASH.ARM64.BlockReplay
import Proofs.AES128GHASH.ARM64.Tail
import Proofs.AES128GHASH.ARM64.Encoding

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted localInstruction)

structure TailAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  nonzero : 0 < (count s).toNat
  short : (count s).toNat < 16
  zeroLow : s.mem.canWrite s.sp 8 = true
  zeroHigh : s.mem.canWrite (s.sp + 8#64) 8 = true
  scratchRead : readPair s s.sp
  apart : ∀ i < (count s).toNat, 16 ≤ (s.readReg64 .x2 + BitVec.ofNat 64 i - s.sp).toNat
  source : ∀ i < (count s).toNat, s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 i) 1 = true
  target : ∀ i < 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 1 = true

def referenceTail (s : Arm64.State) : Block :=
  blockOfBytes fun i => if i.val < (count s).toNat then bytesAt s.mem (s.readReg64 .x2) i.val else 0

def tailInput (s : Arm64.State) := runDecoded (prepareTailCode (count s).toNat) (afterGuards s)
def runTailCycle (s : Arm64.State) := runBlock (tailInput s)
def tailCycleCode (n : Nat) := (emptyGate ++ fullGate) ++ (prepareTailCode n ++ blockCode)

theorem tail_cycle_allowed (n : Nat) : (tailCycleCode n).all localInstruction = true := by
  simp [tailCycleCode, checkStraightLine_permitted outer_code_bound.2.1,
    checkStraightLine_permitted outer_code_bound.2.2.1, prepare_tail_allowed, block_code_local]

theorem tail_guards_effect (s : Arm64.State) (entry : TailAccess s) :
    let ready := afterGuards s
    ready.pc = s.pc + 12#64 ∧ ready.mem = s.mem ∧ ready.sp = s.sp ∧ ready.status = s.status ∧
    ∀ r, ready.readReg64 r = s.readReg64 r := by
  have nonzero : s.readReg64 .x3 ≠ 0#64 := by
    intro z
    have fit := entry.nonzero
    change 0 < (s.readReg64 .x3).toNat at fit
    simp [z] at fit
  have short : ¬ 16 ≤ (s.readReg64 .x3).toNat := Nat.not_le.mpr entry.short
  have skipped : runDecoded emptyGate s = s.setPC (s.pc + 4#64) := by rw [empty_gate_effect, if_neg nonzero]
  let branch := s.setPC (s.pc + 4#64)
  have hit : ¬16 ≤ (branch.readReg64 .x3).toNat := short
  obtain ⟨moves, mem, sp, status, regs⟩ := full_gate_effect branch
  rw [if_neg hit] at moves
  have jump : (runDecoded fullGate branch).pc = s.pc + 12#64 := by
    rw [moves, show branch.pc = s.pc + 4#64 from rfl, BitVec.add_assoc]
    rfl
  dsimp only
  rw [afterGuards, skipped]
  exact ⟨jump, mem, sp, status, regs⟩

structure TailCycleResult (s out : Arm64.State) : Prop where
  hash : (rolling out).pack = mul ((rolling s).pack ^^^ referenceTail s) (key s).pack
  keyFrame : key out = key s
  reduction : hasReduction out
  args : HeaderFrame s out
  stack : out.sp = s.sp
  live : out.status = s.status
  header : out.pc = s.pc
  countZero : count out = 0#64
  memory : ∀ p, 16 ≤ (p - s.sp).toNat → out.mem.cells p = s.mem.cells p
  read : ∀ p w, s.mem.canRead p w = true → out.mem.canRead p w = true
  write : ∀ p w, out.mem.canWrite p w = s.mem.canWrite p w

attribute [local irreducible] afterGuards runBlock

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem tail_cycle_effect {base : BitVec 64} (s : Arm64.State) (atHead : s.pc = base + 0x20#64)
    (running : s.status = .Running) (loaded : (image base).CodeLoaded s.mem)
    (constant : hasReduction s) (entry : TailAccess s) :
    TailCycleResult s (runTailCycle s) ∧
      ∃ obs, Replay (image base) s (tailCycleCode (count s).toNat) obs (runTailCycle s) := by
  let guarded := afterGuards s
  let padded := tailInput s
  obtain ⟨pc, memory, stack, live, regs⟩ := tail_guards_effect s entry
  have placed : guarded.pc = base + 0x2c#64 := by rw [pc, atHead, BitVec.add_assoc]; rfl
  have sameCount : count guarded = count s := regs .x3
  have guardedAligned : guarded.spAligned = true := by unfold Arm64.State.spAligned; rw [stack]; exact entry.aligned
  obtain ⟨tail, observed⟩ := prepare_tail guarded placed (by rw [memory]; exact loaded) (live.trans running)
    guardedAligned (by change 0 < (count guarded).toNat; rw [sameCount]; exact entry.nonzero)
    (by change (count guarded).toNat < 16; rw [sameCount]; exact entry.short)
    (by rw [memory, stack]; exact entry.zeroLow) (by rw [memory, stack]; exact entry.zeroHigh)
    (by intro i fit; rw [regs, stack]; apply entry.apart i; change i < (count guarded).toNat at fit; rwa [sameCount] at fit)
    (by intro i fit; rw [memory, regs]; apply entry.source i; change i < (count guarded).toNat at fit; rwa [sameCount] at fit)
    (by intro i fit; rw [memory, stack]; exact entry.target i fit)
  change TailData guarded (runDecoded (prepareTailCode (count guarded).toNat) guarded) (count guarded).toNat at tail
  rw [sameCount] at tail
  change TailData guarded padded (count s).toNat at tail
  obtain ⟨prepObs, prepReplay⟩ := observed
  have prep : Replay (image base) guarded (prepareTailCode (count s).toNat) prepObs padded := by
    change Replay (image base) guarded (prepareTailCode (count guarded).toNat) prepObs
      (runDecoded (prepareTailCode (count guarded).toNat) guarded) at prepReplay
    rwa [sameCount] at prepReplay
  have pcPadded : padded.pc = base + 0x50#64 := by rw [tail.pc, placed, BitVec.add_assoc]; rfl
  have ptr : padded.readReg64 .x2 = s.sp := tail.source.trans stack
  have word : readPair padded (padded.readReg64 .x2) := by
    obtain ⟨a,b⟩ := entry.scratchRead
    rw [ptr]
    exact ⟨tail.canRead _ _ (by rwa [memory]), tail.canRead _ _ (by rwa [memory])⟩
  have guardReg (r : Arm64.Reg) (kept : r ∈ stableBlockRegs) : padded.readReg64 r = s.readReg64 r :=
    (tail.registers r kept).trans (regs r)
  have k0 : hasReduction padded := (guardReg .x15 (by simp [stableBlockRegs])).trans constant
  have accum : rolling padded = rolling s := by
    change Limbs.mk (padded.readReg64 .x4) (padded.readReg64 .x5) = _
    rw [guardReg .x4 (by simp [stableBlockRegs]), guardReg .x5 (by simp [stableBlockRegs])]
    rfl
  have secretKey : key padded = key s := by
    change Limbs.mk (padded.readReg64 .x6) (padded.readReg64 .x7) = _
    rw [guardReg .x6 (by simp [stableBlockRegs]), guardReg .x7 (by simp [stableBlockRegs])]
    rfl
  have headerFrame : HeaderFrame s padded :=
    ⟨guardReg .x0 (by simp [stableBlockRegs]), guardReg .x1 (by simp [stableBlockRegs]), guardReg .lr (by simp [stableBlockRegs])⟩
  have encoded : (limbsAt padded.mem (padded.readReg64 .x2)).pack = referenceTail s := by
    rw [ptr, limbsAt_bytes]
    unfold referenceTail
    congr 1
    funext i
    unfold bytesAt
    rw [← stack, tail.bytes i.val i.isLt, memory, regs .x2]
    split <;> rfl
  refine And.intro ?_ ?_
  swap
  · let tested := runDecoded emptyGate s
    have nonzero : s.readReg64 .x3 ≠ 0#64 := by
      intro z
      have positive := entry.nonzero
      change 0 < (s.readReg64 .x3).toNat at positive
      simp [z] at positive
    have branch : tested = s.setPC (s.pc + 4#64) := by unfold tested; rw [empty_gate_effect, if_neg nonzero]
    have guardDef : runDecoded fullGate tested = guarded := by unfold tested guarded afterGuards; rfl
    have testedLive : tested.status = .Running := by rw [branch]; exact running
    have testedPC : tested.pc = base + 0x24#64 := by
      rw [branch, show (s.setPC (s.pc + 4#64)).pc = _ from rfl, atHead, BitVec.add_assoc]
      rfl
    obtain ⟨firstObs, first⟩ := fragment_replay outer_code_bound.2.1 atHead loaded testedLive
    obtain ⟨gateObs, route⟩ := fragment_replay outer_code_bound.2.2.1 testedPC
      (first.keeps_code (checkStraightLine_permitted outer_code_bound.2.1) loaded) (guardDef ▸ live.trans running)
    rw [guardDef] at route
    have imageBefore : (image base).CodeLoaded guarded.mem := by rw [memory]; exact loaded
    obtain ⟨blockObs, block⟩ := block_replay padded pcPadded prep.done_running
      (prep.keeps_code (prepare_tail_allowed _) imageBefore) k0 word
    exact ⟨_, (first.append route).append (prep.append block)⟩
  change TailCycleResult s (runBlock padded)
  obtain ⟨hash, keepKey, keepK, abi, m, st, run, next, _, cnt⟩ := run_block_effect padded word k0
  rw [accum, encoded, secretKey] at hash
  refine ⟨hash, keepKey.trans secretKey, keepK, headerFrame.trans abi, st.trans (tail.sp.trans stack),
    run.trans (tail.status.trans live), ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (runBlock padded).pc = _ from next, pcPadded, atHead, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [show count (runBlock padded) = _ from cnt]
    change padded.readReg64 .x3 - 16#64 = 0#64
    rw [tail.count, BitVec.sub_self]
  · intro p off
    exact (congrArg (fun mem : Arm64.Memory => mem.cells p) m).trans
      ((tail.frame p (by rwa [stack])).trans (congrArg (fun mem : Arm64.Memory => mem.cells p) memory))
  · intro p w read
    rw [show (runBlock padded).mem = _ from m]
    exact tail.canRead _ _ (by rwa [memory])
  · intro p w
    rw [show (runBlock padded).mem = _ from m, tail.canWrite, memory]

#print axioms tail_cycle_effect
end AES128GHASH.ARM64
