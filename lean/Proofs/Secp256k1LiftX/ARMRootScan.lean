import Proofs.Secp256k1LiftX.ARMBlock

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad (words_value_injective)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)
open Crypto.P256.PointLoad.ARM64 (mask_zero)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block)

def rootTrace (u : State) := decodedEvents (compareOutput ++ [compareResult]) u
def rootCheck (u : State) := runDecoded (compareOutput ++ [compareResult]) u
def validRoot (s : State) := square (yMont (keyX s)) = rhsMont (keyX s)

attribute [local irreducible] compareOutput

theorem Invocation.check_root {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace}
    (path : LinkedExecution (imageAt base) s trace u)
    (e : Engine base s u (throughRoot (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (linkOffset 5)) :
    let v := rootCheck u
    LinkedExecution (imageAt base) u (rootTrace u) v ∧
      Engine base s v (throughRoot (keyX s)) ∧ v.readReg64 .x0 = 5#64 ∧
      (validRoot s → v.pc = base + 312#64) ∧ (¬validRoot s → v.pc = base + 444#64) := by
  have sq := (e.holds .temporary (square (yMont (keyX s))) rfl).1
  have rhs := (e.holds .rightSide (rhsMont (keyX s)) rfl).1
  let v := runDecoded compareOutput u
  have reads (j : Slot) : ReadBlock u.mem ((work s).slot j).base := by
    have rd := retains_readable path _ (c.read_slot j)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      readable_block _ _ 0 rd.valid rd.read (by change 0 + 32 ≤ 32; decide)
  have scan : FinishScan u v := compare_output_effect u
    (by rw [e.regs.stack]; exact reads .temporary) (by rw [e.regs.stack]; exact reads .rightSide)
  have test : v.readReg64 .x9 = 0#64 ↔ validRoot s := by
    rw [scan.difference,mask_zero,← words_value_injective.eq_iff,e.regs.stack]
    exact iff_of_eq (congrArg₂ Eq sq rhs)
  have branch : rootCheck u = v.setPC (v.pc + if v.readReg64 .x9 = 0#64 then 4#64 else 136#64) := by
    rw [rootCheck,run_append,compare_result_effect]
  have live : (rootCheck u).status = .Running := by rw [branch]; exact scan.running.trans e.regs.live
  refine ⟨c.block path comparison_image.1 site live,?_,?_,?_,?_⟩
  · have mem : (rootCheck u).mem = u.mem := by
      rw [branch]
      exact scan.memory
    refine ⟨?_, by rw [mem]; exact e.frame, by rw [mem]; exact e.holds⟩
    rw [branch]
    constructor
    · exact scan.stack.trans e.regs.stack
    · exact scan.input.trans e.regs.input
    · exact scan.output.trans e.regs.output
    · exact scan.pool.trans e.regs.pool
    · exact scan.tag.trans e.regs.tag
    · exact scan.running.trans e.regs.live
  · rw [branch]; exact scan.code
  · intro ok
    rw [branch]
    change v.pc + _ = _
    rw [if_pos (test.mpr ok),scan.pc,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · intro ok
    rw [branch]
    change v.pc + _ = _
    rw [if_neg (mt test.mp ok),scan.pc,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.ARM64
