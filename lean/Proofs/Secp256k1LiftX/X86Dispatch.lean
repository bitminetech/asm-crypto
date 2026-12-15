import Proofs.Secp256k1LiftX.X86Saved
import Proofs.Secp256k1LiftX.X86Block

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 470000

open Crypto.Poly1305.X86_64 (execute_append)

def prologue := enter ++ setup ++ testTag

def accepted (tag : BitVec 8) : Prop := tag = 2#8 ∨ tag = 3#8

instance (tag : BitVec 8) : Decidable (accepted tag) := by unfold accepted; infer_instance

def dispatch (s : Cpu) := execute prologue s

theorem input_base_hit (s : Cpu) : (inputBuffer s).Contains (inputBuffer s).base :=
  ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide : 0 < 33)⟩

theorem Invocation.saved_input {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (p : BitVec 64)
    (hit : (inputBuffer s).Contains p) :
    (byteView (opened s).mem).cells p = (byteView s.mem).cells p :=
  c.saved.outside p (fun bad => c.stackInput p ⟨c.storage_valid.saved p bad,hit⟩)

structure Dispatched (base : BitVec 64) (s t : Cpu) : Prop where
  regs : Registers base s t
  memory : t.mem = (opened s).mem
  status : t.regs.get .rax = 5#64
  next : t.rip = base + (if accepted (keyTag s) then 54#64 else 563#64)

def configured (s : Cpu) := execute setup (opened s)

theorem Invocation.config {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Setup (opened s) (configured s) := setup_effect _ c.saved.live

theorem Invocation.decision {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    TagDecision (configured s) (dispatch s) := by
  have eq : dispatch s = execute testTag (configured s) := by
    unfold dispatch prologue configured opened
    rw [execute_append,execute_append]
  rw [eq]
  apply tag_decision _ c.config.live
  rw [c.config.pc,c.saved.pc,c.pc,BitVec.add_assoc,BitVec.add_assoc]
  exact c.canonical_site 563 (by decide +kernel)

theorem Invocation.dispatched {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Dispatched base s (dispatch s) := by
  have r := c.saved
  have f := c.config
  have d := c.decision
  have byte : (configured s).mem.read ((configured s).regs.get .rbp) = keyTag s := by
    rw [f.memory,f.input,r.input]
    exact Crypto.ARM64.Imported.read8_of_cell _ (c.saved_input _ (input_base_hit s))
  refine ⟨⟨d.stack.trans (f.stack.trans r.stack),d.input.trans (f.input.trans r.input),
    d.output.trans (f.output.trans r.output),?_,?_,d.live⟩,
    d.memory.trans f.memory,d.code.trans f.code,?_⟩
  · rw [d.pool,f.pool,r.pc,c.pc,BitVec.add_assoc]
    rfl
  · rw [d.tag,byte]

  · rw [d.pc,byte,f.pc,r.pc,c.pc,BitVec.add_assoc,BitVec.add_assoc]
    unfold accepted
    by_cases ok : keyTag s = 2#8 ∨ keyTag s = 3#8
    · rw [if_pos ok,if_pos ok]; rfl
    · rw [if_neg ok,if_neg ok]; rfl

end Crypto.Secp256k1.LiftX.X86_64
