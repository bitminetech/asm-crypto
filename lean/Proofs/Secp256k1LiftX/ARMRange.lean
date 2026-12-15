import Proofs.Secp256k1LiftX.ARMStart
import Proofs.P256PointLoad.ARMDecision

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 225000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.P256.PointLoad.ARM64 (limbs modulusWordsAt)
open Crypto.Kzg.FrFromDigest (digestWords)

def parsed (s : State) := runDecoded checkX (dispatch s)

theorem Invocation.dispatch_engine {base : BitVec 64} {s : State} (c : Invocation base s) :
    Engine base s (dispatch s) initialSlots := by
  refine ⟨c.dispatched.regs,?_,?_⟩
  · rw [c.dispatched.memory]; exact c.saved_frame
  · intro slot val h; cases h

theorem Invocation.modulus_at {base : BitVec 64} {s : State} (c : Invocation base s) :
    (modulusWordsAt (dispatch s)).value = prime := by
  have val := (c.constants c.dispatch_engine).modulus
  unfold modulusWordsAt
  rw [c.dispatched.regs.pool]
  exact val

theorem Invocation.coordinate_at {base : BitVec 64} {s : State} (c : Invocation base s) :
    (digestWords (dispatch s).mem ((dispatch s).readReg64 .x20 + 1#64)).value = keyX s := by
  rw [c.dispatched.regs.input,c.dispatched.memory]
  exact congrArg Crypto.P256.ModAdd.Words.value
    (read_be_limbs_on c.input.valid c.saved_input 1 (by decide : 1 + 32 ≤ 33))

structure Parsed (base : BitVec 64) (s t : State) : Prop where
  engine : Engine base s t initialSlots
  status : t.readReg64 .x0 = 5#64
  value : (limbs t).value = keyX s
  next : t.pc = base + (if keyX s < prime then 120#64 else 444#64)

open Crypto.P256.PointLoad.ARM64 (coordinateGrants modulusGrants checkCore check_core_effect
  branch_condition reject_if_carry isCanonical)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block)
open Crypto.Poly1305.ARM64 (run_append)

theorem Invocation.range_grants {base : BitVec 64} {s : State} (c : Invocation base s) :
    coordinateGrants (dispatch s) 1 ∧ modulusGrants (dispatch s) := by
  have r := c.dispatched.regs
  have input := retains_readable c.start_path _ c.input
  have table := retains_readable c.start_path _ c.table
  have x := readable_block _ _ 1 input.valid input.read (by decide : 1 + 32 ≤ 33)
  have p := readable_block _ _ 0 table.valid table.read (by decide : 0 + 32 ≤ 104)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at p
  constructor
  · unfold coordinateGrants
    rw [r.input]
    exact ⟨x.first,x.second,x.third,x.fourth⟩
  · have pool : (dispatch s).regs.regs 28#5 = (modulusTable base).base := r.pool
    unfold modulusGrants
    rw [pool]
    exact ⟨p.first,p.second,p.third,p.fourth⟩

attribute [local irreducible] checkCore dispatch

theorem Invocation.parse {base : BitVec 64} {s : State} (c : Invocation base s)
    (site : (dispatch s).pc = base + 64#64) : Parsed base s (parsed s) := by
  let u := dispatch s
  let v := runDecoded (checkCore 1) u
  have r := c.dispatched.regs
  have e := c.dispatch_engine
  have d := check_core_effect u 1 c.range_grants.1 c.range_grants.2
  have branch : parsed s = v.setPC (v.pc + if v.pstate.c then 328#64 else 4#64) := by
    rw [parsed,checkX,run_append,xReject,reject_if_carry]
  have memory : (parsed s).mem = u.mem := by rw [branch]; exact d.memory
  have canonical : isCanonical u 1 ↔ keyX s < prime := by
    unfold isCanonical u
    rw [c.modulus_at]
    exact iff_of_eq (congrArg (· < prime) c.coordinate_at)
  have tag : (parsed s).readReg64 .x21 = (keyTag s).setWidth 64 := (check_tag u).trans r.tag
  refine ⟨⟨?_,by rw [memory]; exact e.frame,by rw [memory]; exact e.holds⟩,?_,?_,?_⟩
  · rw [branch] at tag ⊢
    exact ⟨d.stack.trans r.stack,d.input.trans r.input,d.output.trans r.output,d.pool.trans r.pool,tag,d.running.trans r.live⟩
  · rw [branch]
    change v.readReg64 .x0 = 5#64
    exact d.code.trans c.dispatched.status
  · rw [branch]
    change (limbs v).value = _
    exact (congrArg Crypto.P256.ModAdd.Words.value d.value).trans c.coordinate_at
  · rw [branch]
    change v.pc + _ = _
    have cond := branch_condition d
    change v.pstate.c = _ at cond
    rw [cond,show v.pc = base + 64#64 + 52#64 from d.pc.trans (congrArg (· + 52#64) site)]
    by_cases ok : keyX s < prime
    · rw [if_pos (canonical.mpr ok),if_pos ok,BitVec.add_assoc,BitVec.add_assoc]; rfl
    · rw [if_neg (mt canonical.mp ok),if_neg ok,BitVec.add_assoc,BitVec.add_assoc]; rfl

end Crypto.Secp256k1.LiftX.ARM64
