import Proofs.Secp256k1LiftX.X86Grants

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.X86_64 (fieldRun fieldCode field_effect fieldMemory field_checked)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.LocalReplay (fragment_replay)
open Crypto.P256.ModMul.X86_64 (scratchRegion pushed_byte)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

theorem Invocation.run_field {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v : Cpu} {trace} {i : CallIndex}
    (path : LinkedReplay (family base) a s trace v)
    (e : Engine base s u (before (keyX s) i))
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (entry : EnteredCall i base u v) (op : FieldOp) (kind : (plan i).op = .field op) :
    LinkedReplay (family base) a v (Crypto.X86_64.LocalReplay.observe (fieldCode op) v) (fieldRun op v) ∧
      Engine base s (fieldRun op v) (afterCall (keyX s) i) ∧
      (fieldRun op v).rip = base + BitVec.ofNat 64 (linkOffset i) := by
  have addr := e.regs.addresses i site entry
  have val := addr.values (c.prepared e entry)
  have pc := entry.pc.trans (target_field base i op kind)
  have args := c.field_inputs e entry addr op
  have canon : canonical (v.mem.readSize .q (v.regs.get .rsp)) = true := by rw [entry.link]; exact c.callReturn i
  obtain ⟨words, done⟩ := field_effect op v args entry.live canon
  have data := c.field_grants e.regs entry addr op args done.live
  have code := path.keeps_code (c.access (.field op)) (c.code (.field op))
  obtain ⟨events, replay⟩ := fragment_replay (field_checked op)
    (base := fieldBase base op) (by simpa using pc) code ⟨(c.access (.field op)).code,(c.access (.field op)).separate⟩ data done.live
  have seen := replay.observes
  subst events
  refine ⟨field_linked (op := op) replay, ?_, done.pc.trans entry.link⟩
  have changed : (storage base s).Modifies (byteView (fieldRun op v).mem) (byteView u.mem) (plan i).result := by
    rw [done.memory,addr.result]
    intro p outside apart
    have gap := caller_outside_delta _ (c.work_valid.slot (plan i).result) p apart
    refine (writeWords_outside _ _ _ 4 p gap).trans (Eq.trans ?_ (c.link_outside e.regs entry p outside))
    cases op with
    | add | sub =>
      simp only [fieldMemory,addr.result]
      exact writeWords_outside _ _ _ 4 p gap
    | mul =>
      have shape : scratchRegion v = scratch s :=
        congrArg (fun p => Region.mk p 48) (scratch_address e.regs entry)
      have away : ¬(scratchRegion v).Contains p :=
        fun hit => outside (c.scratch_nested p (shape ▸ hit))
      have distance := caller_outside_delta _ (shape.symm ▸ c.scratch_valid : (scratchRegion v).Valid) p away
      simp [fieldMemory,byteView,Arm64.Memory.ofFn,pushed_byte v p distance]
  refine ⟨?_,e.frame.update c.storage_valid changed,
    Storage.Modifies.completed c.storage_valid i (keyX s) changed e.holds ?_⟩
  · have tag : (fieldRun op v).regs.get .r12 = v.regs.get .r12 := by
      cases op with
      | mul => exact mul_tag v args.1 entry.live canon args.2.2 args.2.1
      | add => exact add_tag v args
      | sub => exact sub_tag v args
    exact ⟨by rw [done.stack,entry.stack,BitVec.sub_add_cancel,e.regs.stack],
      done.input.trans (entry.input.trans e.regs.input),
      done.output.trans (entry.output.trans e.regs.output),
      done.constants.trans (entry.pool.trans e.regs.pool),
      tag.trans (entry.tag.trans e.regs.tag),done.live⟩
  · have eq := done.value
    simp only [field_read,val.modulus,val.leftWord,val.rightWord] at eq
    unfold WorkingMemory.words
    rw [done.memory,addr.result,kind]
    change (Crypto.P256.ModAdd.ARM64.readLimbs _ ((work s).slot (plan i).result).base).value = _
    exact (congrArg Crypto.P256.ModAdd.Words.value (read_written_limbs (fieldMemory op v) ((work s).slot (plan i).result).base words)).trans eq

end Crypto.Secp256k1.LiftX.X86_64
