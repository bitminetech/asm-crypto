import Proofs.P256Verify.ARMSaved

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.P256.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Sign.ARM64 (loadOrder load_order Kept)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)

private theorem take_r (s : State) :
    runDecoded [.bCond .CS 620] s = s.setPC (s.pc + if s.pstate.c then 620#64 else 4#64) := by
  cases h : s.pstate.c <;> simp [runDecoded,execInstWithSvc,ConditionHolds,State.advancePC,State.setPC,h]

attribute [local irreducible] runDecoded

theorem boundR_effect (s : State) (h : Sign.ARM64.Ready s) :
    GateResult s (runDecoded boundR s)
      (s.pc + if (limbs s).value < order then 28#64 else 644#64) := by
  let b := runDecoded loadOrder s
  let t := runDecoded compareModulus b
  obtain ⟨ord,word,k⟩ := load_order s h
  have cmp : Crypto.P256.PointLoad.ARM64.Comparison b t := compare_effect b
  have regs (i : BitVec 5) (lo : 18#5 ≤ i) (hi : i < 31#5) :
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
    simpa only [State.readReg64,cmp.registers] using (k.saved i lo hi)
  have below : t.pstate.c = false ↔ (limbs s).value < order := by
    rw [cmp.carry,Bool.not_eq_false',borrow_limbs]
    unfold b; rw [word,ord,orderWords_value,show PublicKey.order = order from rfl]
  rw [boundR,run_append,run_append,take_r]
  refine ⟨⟨cmp.stack.trans k.stack,regs 20 (by decide) (by decide),
    regs 21 (by decide) (by decide),
    regs 22 (by decide) (by decide),
    regs 26 (by decide) (by decide),
    regs 23 (by decide) (by decide),
    regs 18 (by decide) (by decide),
    cmp.status.trans (k.live.trans h.live)⟩,?_,cmp.memory.trans k.memory,?_⟩
  · change limbs t = _
    simp only [limbs,State.readReg64,cmp.registers]
    exact word
  · change t.pc + (if t.pstate.c then 620#64 else 4#64) = _
    have loc : t.pc = s.pc + 24#64 := by rw [cmp.pc]; unfold b; rw [k.pc,BitVec.add_assoc]; rfl
    simp only [loc,← below]
    cases t.pstate.c <;> simp [BitVec.add_assoc]

end Crypto.P256.Verify.ARM64
