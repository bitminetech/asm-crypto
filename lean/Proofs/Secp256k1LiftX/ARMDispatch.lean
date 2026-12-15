import Proofs.Secp256k1LiftX.ARMSaved
import Proofs.Secp256k1LiftX.ARMBlock

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 470000

open Crypto.Poly1305.ARM64 (run_append)

def dispatch (s : State) := runDecoded prologue s

theorem input_base_hit (s : State) : (inputBuffer s).Contains (inputBuffer s).base :=
  ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide : 0 < 33)⟩

theorem Invocation.saved_input {base : BitVec 64} {s : State} (c : Invocation base s) (p : BitVec 64)
    (hit : (inputBuffer s).Contains p) :
    (opened s).mem.cells p = s.mem.cells p :=
  c.saved.outside p (fun bad => c.stackInput p ⟨c.storage_valid.saved p bad,hit⟩)

structure Dispatched (base : BitVec 64) (s t : State) : Prop where
  regs : Registers base s t
  memory : t.mem = (opened s).mem
  status : t.readReg64 .x0 = 5#64
  next : t.pc = base + (if accepted (keyTag s) then 64#64 else 444#64)

def configured (s : State) := runDecoded setup (opened s)

theorem Invocation.config {base : BitVec 64} {s : State} (c : Invocation base s) :
    Setup (opened s) (configured s) := setup_effect _

theorem Invocation.decision {base : BitVec 64} {s : State} (c : Invocation base s) :
    TagDecision (configured s) (dispatch s) := by
  have eq : dispatch s = runDecoded testTag (configured s) := by
    unfold dispatch prologue configured opened
    rw [run_append,run_append]
  rw [eq]
  apply tag_decision
  change (configured s).mem.canRead ((configured s).readReg64 .x20) 1 = true
  rw [c.config.memory,c.saved.memory,c.config.input,c.saved.input]
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (c.input.read _ (input_base_hit s))

theorem Invocation.dispatched {base : BitVec 64} {s : State} (c : Invocation base s) :
    Dispatched base s (dispatch s) := by
  have r := c.saved
  have f := c.config
  have d := c.decision
  have byte : (configured s).mem.read8 ((configured s).readReg64 .x20) = keyTag s := by
    rw [f.memory,f.input,r.input]
    exact Crypto.ARM64.Imported.read8_of_cell _ (c.saved_input _ (input_base_hit s))
  refine ⟨⟨d.stack.trans (f.stack.trans r.stack),d.input.trans (f.input.trans r.input),
    d.output.trans (f.output.trans r.output),?_,?_,d.running.trans (f.running.trans r.live)⟩,
    d.memory.trans f.memory,d.statusCode.trans f.statusCode,?_⟩
  · rw [d.modulus,f.modulus,r.pc,c.start,BitVec.add_assoc]
    rfl
  · rw [d.tag,byte]

  · rw [d.pc,byte,f.pc,r.pc,c.start,BitVec.add_assoc,BitVec.add_assoc]
    by_cases ok : accepted (keyTag s)
    · rw [if_pos ok,if_pos ok]; rfl
    · rw [if_neg ok,if_neg ok]; rfl

end Crypto.Secp256k1.LiftX.ARM64
