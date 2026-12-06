import Proofs.BlsG1Add.ARMSelectorFlags
import Proofs.BlsG1Add.ARMInfinityValue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open EthLib.Cryptography.Bls (Fp G1)

def poolEntry (s : State) : State := runDecoded poolLoad (predicates s)
def didFill (s : State) : State := runDecoded materialize (poolEntry s)
def readyLoop (s : State) : State := runDecoded loopSetup (didFill s)

structure SetupLoopFacts (s t : State) : Prop where
  generic : generalCandidate t = s.readReg64 .x3+576#64
  doubled : doubleCandidate t = s.readReg64 .x3+288#64
  infinity : infinityCandidate t = s.readReg64 .x3
  counter : t.readReg64 .x12 = 9#64
  effect : ScanEffect s t 16#64

theorem setup_loop (s : State) : SetupLoopFacts s (runDecoded loopSetup s) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [loopSetup, generalCandidate, doubleCandidate,
      infinityCandidate, Crypto.Poly1305.ARM64.addImm, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, addWithCarry64_add]

def preservedDuringFill (i : Nat) : Bool := i ≤ 7 || 18 ≤ i

theorem pool_frame (s : State) : RegisterFrame preservedDuringFill s (runDecoded poolLoad s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem fill_frame (s : State) : RegisterFrame preservedDuringFill s (runDecoded materialize s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem setup_frame (s : State) : RegisterFrame preservedDuringFill s (runDecoded loopSetup s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

theorem pool_position (s : State) :
    poolPtr (poolEntry s) = (predicates s).pc - 3944#64 ∧
      infinityDst (poolEntry s) = (predicates s).readReg64 .x3 :=
  ⟨(locate_pool (predicates s)).1, (locate_pool (predicates s)).2.1⟩

structure SelectorPrepared (before flags after : State) : Prop where
  first : originalFirst after = before.readReg64 .x0
  second : originalSecond after = before.readReg64 .x1
  dst : destination after = before.readReg64 .x2
  generic : generalCandidate after = before.readReg64 .x3+576#64
  doubled : doubleCandidate after = before.readReg64 .x3+288#64
  infinity : infinityCandidate after = before.readReg64 .x3
  constant : pointValue after.mem (infinityCandidate after) = coordinates (G1.zero : G1 Fp)
  masks : ∀ r : BitVec 5, 4 ≤ r.toNat → r.toNat ≤ 7 →
    after.readReg64 (.gpr r) = flags.readReg64 (.gpr r)
  counter : after.readReg64 .x12 = 9#64
  frame : ∀ p, ¬(pointRegion (before.readReg64 .x3)).Contains p → after.mem.cells p = before.mem.cells p
  pc : after.pc = before.pc + 376#64
  sp : after.sp = before.sp
  lr : after.readReg64 .lr = before.readReg64 .lr
  live : after.status = before.status

private theorem prepared_of_effects {s p pool filled out : State}
    (flags : PredicateFacts s p) (place : ScanEffect p pool 12#64)
    (poolDest : infinityDst pool = p.readReg64 .x3) (rights : FillRights pool)
    (writes : FillFacts pool filled 3) (setup : SetupLoopFacts filled out)
    (fillFrame : RegisterFrame preservedDuringFill p filled)
    (setupFrame : RegisterFrame preservedDuringFill filled out)
    (zero : pointValue filled.mem (infinityDst pool) = coordinates (G1.zero : G1 Fp)) :
    SelectorPrepared s p out := by
  have final := fillFrame.trans setupFrame
  have main := (fillFrame.regs 3#5 (by decide)).trans (flags.keep.regs 3#5 (by decide))
  have mem := place.mem.trans flags.effect.mem
  have fillDst := poolDest.trans (flags.keep.regs 3#5 (by decide))
  have infinityPtr := setup.infinity.trans main
  refine ⟨(final.regs 0#5 (by decide)).trans (flags.keep.regs 0#5 (by decide)),
    (final.regs 1#5 (by decide)).trans (flags.keep.regs 1#5 (by decide)),
    (final.regs 2#5 (by decide)).trans (flags.keep.regs 2#5 (by decide)),
    setup.generic.trans (congrArg (· + 576#64) main), setup.doubled.trans (congrArg (· + 288#64) main),
    infinityPtr, ?_, ?_, setup.counter, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setup.effect.mem, infinityPtr, ← fillDst]
    exact zero
  · intro r low high
    exact final.regs r (by simp [preservedDuringFill, high])
  · intro addr away
    rw [setup.effect.mem, writes.mem]
    have untouched := stores_outside rights.targetValid pool.mem (fillPlan (poolWord pool) 3) addr
      (fun hit => away (fillDst ▸ hit))
    exact untouched.trans (congrArg (fun m : Arm64.Memory => m.cells addr) mem)
  · rw [setup.effect.pc, writes.pc, place.pc, flags.effect.pc, BitVec.add_assoc,
      BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · exact setup.effect.sp.trans (writes.sp.trans (place.sp.trans flags.effect.sp))
  · exact (final.regs 30#5 (by decide)).trans (flags.keep.regs 30#5 (by decide))
  · exact setup.effect.live.trans (writes.live.trans (place.live.trans flags.effect.live))

theorem pool_stack (s : State) : (runDecoded poolLoad s).sp = s.sp := by
  simp [poolLoad, runDecoded, Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.advancePC, State.writeReg, State.writeReg64]

attribute [local irreducible] predicates

theorem prepared (s : State) (pred : PredicateRights s) (rights : FillRights (poolEntry s))
    (one : (readWords (poolEntry s).mem (poolPtr (poolEntry s))).value = 2^384%modulus) :
    SelectorPrepared s (predicates s) (readyLoop s) := by
  have locate := locate_pool (predicates s)
  have frame : ScanEffect (predicates s) (poolEntry s) 12#64 :=
    ⟨locate.2.2.1, pool_stack (predicates s), locate.2.2.2.1, locate.2.2.2.2⟩
  have writes : FillFacts (poolEntry s) (didFill s) 3 := by
    change FillFacts (poolEntry s) (runDecoded materialize (poolEntry s)) 3
    rw [materialize_pairs]
    exact fill_result (poolEntry s) rights 3 (by decide)
  have flags : PredicateFacts s (predicates s) := predicate_facts s pred
  have registersA : RegisterFrame preservedDuringFill (predicates s) (poolEntry s) := pool_frame (predicates s)
  have registersB : RegisterFrame preservedDuringFill (poolEntry s) (didFill s) := fill_frame (poolEntry s)
  have registers : RegisterFrame preservedDuringFill (predicates s) (didFill s) :=
    registersA.trans registersB
  have setup : SetupLoopFacts (didFill s) (readyLoop s) := setup_loop (didFill s)
  have registersC : RegisterFrame preservedDuringFill (didFill s) (readyLoop s) := setup_frame (didFill s)
  have zero : pointValue (didFill s).mem (infinityDst (poolEntry s)) = coordinates (G1.zero : G1 Fp) :=
    filled_zero (poolEntry s) rights one
  exact prepared_of_effects (s := s) (p := predicates s) (pool := poolEntry s)
    (filled := didFill s) (out := readyLoop s) flags frame (pool_position s).2 rights writes
    setup registers registersC zero

end Crypto.BlsG1Add.ARM64
