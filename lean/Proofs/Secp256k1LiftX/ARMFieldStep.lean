import Proofs.Secp256k1LiftX.ARMGrants

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.ARM64 (fieldRun fieldCode field_effect)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (fieldRead)

theorem Invocation.run_field {base : BitVec 64} {s : State} (c : Invocation base s) {u v : State} {trace} {i : CallIndex}
    (path : LinkedExecution (imageAt base) s trace v)
    (e : Engine base s u (before (keyX s) i))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (entry : EnteredCall i base u v) (op : FieldOp) (kind : (plan i).op = .field op) :
    LinkedExecution (imageAt base) v (Crypto.HMACSHA256.ARM64.decodedEvents (fieldCode op) v) (fieldRun op v) ∧
      Engine base s (fieldRun op v) (afterCall (keyX s) i) ∧
      (fieldRun op v).pc = base + BitVec.ofNat 64 (linkOffset i) := by
  have addr := e.regs.addresses i site entry
  have val := addr.values (c.prepared e entry)
  have pc := entry.pc.trans (target_field base i op kind)
  have args := c.field_access e entry addr op path
  obtain ⟨words, done⟩ := field_effect op v args
    (by unfold fieldRead; rw [val.leftWord,val.modulus]; exact val.leftBound)
    (by unfold fieldRead; rw [val.rightWord,val.modulus]; exact val.rightBound)
  have live := done.live.trans (entry.status.trans e.regs.live)
  obtain ⟨events, replay, rfl⟩ := leaf_path op v pc (path.keeps_code (c.loaded (.field op))) live
  refine ⟨replay, ?_, done.pc.trans entry.link⟩
  have changed : (storage base s).Modifies (fieldRun op v).mem u.mem (plan i).result := by
    rw [done.memory,addr.result]
    exact Storage.write c.storage_valid _ _ (fun p _ => by rw [entry.memory])
  refine ⟨?_,e.frame.update c.storage_valid changed,
    Storage.Modifies.completed c.storage_valid i (keyX s) changed e.holds ?_⟩
  · exact ⟨done.stack.trans (entry.stack.trans e.regs.stack),
      (done.nonvolatile.regs 20#5 rfl).trans (entry.input.trans e.regs.input),
      (done.nonvolatile.regs 19#5 rfl).trans (entry.output.trans e.regs.output),
      (done.nonvolatile.regs 28#5 rfl).trans (entry.pool.trans e.regs.pool),
      (field_tag op v).trans (entry.tag.trans e.regs.tag),live⟩
  · have eq := done.value
    simp only [fieldRead,val.modulus,val.leftWord,val.rightWord] at eq
    unfold WorkingMemory.words
    rw [done.memory,addr.result,kind]
    change (Crypto.P256.ModAdd.ARM64.readLimbs _ ((work s).slot (plan i).result).base).value = _
    rw [read_written_limbs]
    exact eq

end Crypto.Secp256k1.LiftX.ARM64
