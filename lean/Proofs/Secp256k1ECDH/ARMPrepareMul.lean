import Proofs.Secp256k1ECDH.ARMSetup

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (valid)

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock writeLimbs readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def mulPrepared (s : State) [Prefix s] := runDecoded storeScalar (tested s)

theorem setup_native_shape (s : State) [Prefix s] : runDecoded setupMul (tested s) = mulPrepared s := rfl

theorem accepted_pc {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) :
    (tested s).pc = base + 136#64 := by
  have gate := native_gate c
  have before := enter_native c
  rw [gate.pc, before.value, yes, before.pc, BitVec.add_assoc]
  rfl

theorem local_address {s t : State} (stack : t.sp = s.sp - 384#64) (off : Nat) :
    t.sp + BitVec.ofNat 64 off = (frame s).base + BitVec.ofNat 64 (928 + off) := by
  unfold frame stackRegion
  rw [stack, BitVec.ofNat_add]
  bv_omega

structure PreservedRights (s t : State) : Prop where
  read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true
  write : ∀ p n, s.mem.canWrite p n = true → t.mem.canWrite p n = true

private theorem PreservedRights.trans {s t u : State} (a : PreservedRights s t) (b : PreservedRights t u) :
    PreservedRights s u := ⟨fun p n r => b.read _ _ (a.read _ _ r), fun p n r => b.write _ _ (a.write _ _ r)⟩

private theorem same_rights {s t : State} (h : t.mem = s.mem) : PreservedRights s t :=
  ⟨fun _ _ r => h.symm ▸ r, fun _ _ r => h.symm ▸ r⟩

private theorem stored_rights {s t : State} (p : BitVec 64) (w : Crypto.P256.ModAdd.Words)
    (h : t.mem = writeLimbs s.mem p w) : PreservedRights s t := by
  constructor
  · intro q n before
    rw [h, writeLimbs]
    exact writeWords_canRead _ _ _ _ _ _ before
  · intro q n before
    rw [h, writeLimbs, writeWords_canWrite]
    exact before

private theorem gated_rights {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) : PreservedRights s (tested s) := by
  have h := native_gate c
  exact ⟨fun p n r => by rw [h.memory]; exact c.facts.read p n r,
    fun p n r => by rw [h.memory]; exact c.facts.write p n r⟩

private theorem block_write {base : BitVec 64} {s t : State} [Prefix s] (c : Entry base s)
    (rights : PreservedRights s t) (sp : t.sp = s.sp - 384#64) (off : Nat) (fits : off + 32 ≤ 384) :
    WriteBlock t.mem (t.sp + BitVec.ofNat 64 off) := by
  have each (i : Nat) (bound : i + 8 ≤ 32) :
      t.mem.canWrite (t.sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i) 8 = true := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, local_address sp]
    exact rights.write _ _ (caller_region_write _ _ c.frameWrite.valid c.frameWrite.write _ _ (by
      change 928 + (off + i) + 8 ≤ 1312
      omega))
  exact ⟨by simpa only [BitVec.add_zero] using each 0 (by decide), each 8 (by decide),
    each 16 (by decide), each 24 (by decide)⟩

structure Setup (base : BitVec 64) (s : State) [Prefix s] : Prop where
  scalar : ScalarStored (tested s) (mulPrepared s)
  scalarSP : (tested s).sp = s.sp - 384#64
  stack : (mulPrepared s).sp = s.sp - 384#64
  pc : (mulPrepared s).pc = base + 148#64
  output : (mulPrepared s).readReg64 .x20 = s.readReg64 .x2
  live : (mulPrepared s).status = .Running
  rights : PreservedRights s (mulPrepared s)

theorem prepare_mul {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (yes : valid (inputValue s) = true) :
    Setup base s := by
  have ent := enter_native c
  have gate := native_gate c
  have stack := gate.stack.trans ent.stack
  have pa := gated_rights c
  have sw : WriteBlock (tested s).mem (tested s).sp := by
    have h := block_write c pa stack 0 (by decide)
    change WriteBlock (tested s).mem ((tested s).sp + 0#64) at h
    rwa [BitVec.add_zero] at h
  have scalar : ScalarStored (tested s) (mulPrepared s) := scalar_stored (tested s) sw
  refine ⟨scalar, stack, scalar.sp.trans stack, ?_, scalar.output.trans (gate.output.trans ent.output),
    scalar.live.trans (gate.live.trans ent.live), pa.trans (stored_rights _ _ scalar.memory)⟩
  rw [scalar.pc,accepted_pc c yes,BitVec.add_assoc]
  rfl

end Crypto.Secp256k1.ECDH.ARM64
