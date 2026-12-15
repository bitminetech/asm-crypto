import Proofs.Secp256k1LiftX.RISCVGrants

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldRun fieldCode field_effect)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.P256.PointLoad.RISCV64 (fieldRead fieldMemory)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.P256.ModMul.RISCV64 (save_outside)

def extended (op : Crypto.AES128CTR.RISCV64.Op) : Crypto.X25519.Invert.RISCV64.Op := .core op

private theorem checked (base : Addr) (op : FieldOp) :
    checkFragment (imagesAt base) (.field op) 0 ((fieldCode op).map extended) = true := by
  have same (off : Nat) (ops : List Crypto.X25519.Invert.RISCV64.Op) :
      checkFragment (imagesAt base) (.field op) off ops = checkFragment (imagesAt 0) (.field op) off ops := by
    induction ops generalizing off with
    | nil => rfl
    | cons a rest ih =>
      simp only [checkFragment, ih]
      cases op <;> rfl
  rw [same]
  cases op <;> decide +kernel

private theorem lift_data {ops : List Crypto.AES128CTR.RISCV64.Op} {s : CPU}
    (data : Crypto.AES128CTR.RISCV64.DataGrants ops s) : DataGrants (ops.map extended) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih => exact ⟨data.1, ih data.2⟩

private theorem lift_exec (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.execute (ops.map extended) s =
      Crypto.P256.ModAdd.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

theorem Invocation.run_field {base : BitVec 64} {s : CPU} (c : Invocation base s) {u v : CPU} {trace} {i : CallIndex}
    (path : Replay (imagesAt base) s trace v)
    (e : Engine base s u (before (keyX s) i))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (entry : EnteredCall i base u v) (op : FieldOp) (kind : (plan i).op = .field op) :
    Replay (imagesAt base) v (observations ((fieldCode op).map extended) v) (fieldRun op v) ∧
      Engine base s (fieldRun op v) (afterCall (keyX s) i) ∧
      (fieldRun op v).pc = base + BitVec.ofNat 64 (linkOffset i) := by
  have addr := e.regs.addresses i site entry
  have val := addr.values (c.prepared e entry)
  have pc := entry.pc.trans (target_field base i op kind)
  have args := c.field_inputs e entry addr op
  have grants := c.field_grants path e.regs entry addr op
  obtain ⟨words, done⟩ := field_effect op v args
  have replay := fragment_replay (checked base op)
    (by simpa using pc) (path.keeps_code c.code) (path.keeps_exec (c.fieldExec op)) (lift_data grants)
  rw [lift_exec] at replay
  refine ⟨replay, ?_, done.pc.trans entry.link⟩
  have changed : (storage base s).Modifies (fieldRun op v).mem u.mem (plan i).result := by
    rw [done.memory,addr.result]
    apply Storage.write c.storage_valid
    intro p outside
    rw [← entry.memory]
    cases op with
    | add | sub => rfl
    | mul =>
      have shape : Crypto.P256.ModMul.RISCV64.stackRegion v = scratch s :=
        congrArg (fun p => Region.mk p 32) (scratch_address e.regs entry)
      exact save_outside v (shape.symm ▸ c.scratch_valid) p
        (fun hit => outside (c.scratch_nested p (shape ▸ hit)))
  refine ⟨?_,e.frame.update c.storage_valid changed,
    Storage.Modifies.completed c.storage_valid i (keyX s) changed e.holds ?_⟩
  · exact ⟨done.stack.trans (entry.stack.trans e.regs.stack),
      done.input.trans (entry.input.trans e.regs.input),
      done.output.trans (entry.output.trans e.regs.output),
      done.pool.trans (entry.pool.trans e.regs.pool),
      (field_tag op v args).trans (entry.tag.trans e.regs.tag)⟩
  · have eq := done.value
    simp only [fieldRead,val.modulus,val.leftWord,val.rightWord] at eq
    unfold WorkingMemory.words
    rw [done.memory,addr.result,kind]
    change (Crypto.P256.ModAdd.ARM64.readLimbs _ ((work s).slot (plan i).result).base).value = _
    exact (congrArg Crypto.P256.ModAdd.Words.value (read_written_limbs (fieldMemory op v) ((work s).slot (plan i).result).base words)).trans eq

end Crypto.Secp256k1.LiftX.RISCV64
