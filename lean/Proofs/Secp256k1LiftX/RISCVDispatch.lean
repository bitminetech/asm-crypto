import Proofs.Secp256k1LiftX.RISCVSaved
import Proofs.Secp256k1LiftX.RISCVBlock

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 470000

open Crypto.X25519.Add.RISCV64 (execute_append)

def dispatch (s : CPU) := execute prologue s

theorem input_base_hit (s : CPU) : (inputBuffer s).Contains (inputBuffer s).base :=
  ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide : 0 < 33)⟩

theorem Invocation.saved_input {base : BitVec 64} {s : CPU} (c : Invocation base s) (p : BitVec 64)
    (hit : (inputBuffer s).Contains p) :
    (opened s).mem.cells p = s.mem.cells p :=
  c.saved.outside p (fun bad => c.stackInput p ⟨c.storage_valid.saved p bad,hit⟩)

structure Dispatched (base : BitVec 64) (s t : CPU) : Prop where
  regs : Registers base s t
  memory : t.mem = (opened s).mem
  status : t.reg 10 = 5#64
  next : t.pc = base + (if accepted (keyTag s) then 56#64 else 682#64)

def configured (s : CPU) := execute setup (opened s)

theorem Invocation.config {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Setup (opened s) (configured s) := setup_effect _

theorem Invocation.decision {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    TagDecision (configured s) (dispatch s) := by
  have eq : dispatch s = execute testTag (configured s) := by
    unfold dispatch prologue configured opened
    rw [execute_append,execute_append]
  rw [eq]
  exact tag_decision _

theorem Invocation.dispatched {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Dispatched base s (dispatch s) := by
  have r := c.saved
  have f := c.config
  have d := c.decision
  have byte : (configured s).mem.read8 ((configured s).reg 18) = keyTag s := by
    rw [f.memory,f.input,r.input]
    exact Crypto.ARM64.Imported.read8_of_cell _ (c.saved_input _ (input_base_hit s))
  refine ⟨⟨d.stack.trans (f.stack.trans r.stack),d.input.trans (f.input.trans r.input),
    d.output.trans (f.output.trans r.output),?_,?_⟩,
    d.memory.trans f.memory,d.code.trans f.code,?_⟩
  · rw [d.pool,f.pool,r.pc,c.pc,BitVec.add_assoc]
    rfl
  · rw [d.tag,byte]
  · have byte' : (configured s).mem.read8 ((configured s).reg 18#5) = keyTag s := byte
    rw [d.pc,byte',f.pc,r.pc,c.pc,BitVec.add_assoc,BitVec.add_assoc]
    by_cases ok : accepted (keyTag s)
    · rw [if_pos ok,if_pos ok]; rfl
    · rw [if_neg ok,if_neg ok]; rfl

end Crypto.Secp256k1.LiftX.RISCV64
