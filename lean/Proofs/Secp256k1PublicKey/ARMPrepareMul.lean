import Proofs.Secp256k1PublicKey.ARMSetup

namespace Crypto.Secp256k1.PublicKey.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock writeLimbs readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def scalarSaved (s : State) := runDecoded storeScalar (tested s)
def generatorLocated (s : State) := runDecoded (locate 0x1ba0#64) (scalarSaved s)
def copiedX (s : State) := runDecoded (tableCopy 32 0) (generatorLocated s)
def copiedY (s : State) := runDecoded (tableCopy 64 32) (copiedX s)
def unitLocated (s : State) := runDecoded (locate 0x1a9c#64) (copiedY s)
def mulPrepared (s : State) := runDecoded (tableCopy 96 40) (unitLocated s)

theorem setup_native_shape (s : State) : runDecoded setupMul (tested s) = mulPrepared s := by
  simp only [setupMul, run_append, mulPrepared, unitLocated, copiedY, copiedX, generatorLocated, scalarSaved]

theorem accepted_pc {base : BitVec 64} {s : State} (c : Entry base s) (yes : valid (inputValue s) = true) :
    (tested s).pc = base + 116#64 := by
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

private theorem gated_rights {base : BitVec 64} {s : State} (c : Entry base s) : PreservedRights s (tested s) := by
  have h := (native_gate c).memory.trans ((enter_native c).memory.trans (framed_effect c).memory)
  constructor
  · intro p n grant
    rw [h, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ grant
  · intro p n grant
    rw [h, frameMem, writeWords_canWrite]
    exact grant

private theorem block_write {base : BitVec 64} {s t : State} (c : Entry base s)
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

private theorem block_read {base : BitVec 64} {s t : State} (c : Entry base s)
    (rights : PreservedRights s t) (off : Nat) (fits : off + 32 ≤ 368) :
    ReadBlock t.mem ((constants base).base + BitVec.ofNat 64 off) := by
  have each (i : Nat) (bound : i + 8 ≤ 32) :
      t.mem.canRead ((constants base).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) 8 = true := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.read _ _ (caller_region_read _ _ c.table.valid c.table.read _ _ (by
      change off + i + 8 ≤ 368
      omega))
  exact ⟨by simpa only [BitVec.add_zero] using each 0 (by decide), each 8 (by decide),
    each 16 (by decide), each 24 (by decide)⟩

structure Setup (base : BitVec 64) (s : State) : Prop where
  scalar : ScalarStored (tested s) (scalarSaved s)
  generator : Located 0x1ba0#64 (scalarSaved s) (generatorLocated s)
  first : Copied 32 0 (generatorLocated s) (copiedX s)
  second : Copied 64 32 (copiedX s) (copiedY s)
  modulus : Located 0x1a9c#64 (copiedY s) (unitLocated s)
  unit : Copied 96 40 (unitLocated s) (mulPrepared s)
  scalarSP : (tested s).sp = s.sp - 384#64
  generatorAddress : (generatorLocated s).readReg64 .x17 = (constants base).base + 208#64
  modulusAddress : (unitLocated s).readReg64 .x17 = (constants base).base
  stack : (mulPrepared s).sp = s.sp - 384#64
  pc : (mulPrepared s).pc = base + 208#64
  output : (mulPrepared s).readReg64 .x20 = s.readReg64 .x1
  live : (mulPrepared s).status = .Running
  rights : PreservedRights s (mulPrepared s)

theorem prepare_mul {base : BitVec 64} {s : State} (c : Entry base s) (yes : valid (inputValue s) = true) :
    Setup base s := by
  have ent := enter_native c
  have gate := native_gate c
  have stack := gate.stack.trans ent.stack
  have pa := gated_rights c
  have sw : WriteBlock (tested s).mem (tested s).sp := by
    have h := block_write c pa stack 0 (by decide)
    change WriteBlock (tested s).mem ((tested s).sp + 0#64) at h
    rwa [BitVec.add_zero] at h
  have scalar : ScalarStored (tested s) (scalarSaved s) := scalar_stored (tested s) sw
  have gen : Located 0x1ba0#64 (scalarSaved s) (generatorLocated s) := located _ _
  have genAddress : (generatorLocated s).readReg64 .x17 = (constants base).base + 208#64 := by
    rw [gen.address, scalar.pc, accepted_pc c yes]
    simp only [constants, BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  have gsp := gen.sp.trans (scalar.sp.trans stack)
  have pb := (pa.trans (stored_rights _ _ scalar.memory)).trans (same_rights gen.memory)
  have readX : ReadBlock (generatorLocated s).mem ((generatorLocated s).readReg64 .x17 + (0#12).zeroExtend 64) := by
    rw [genAddress]
    change ReadBlock (generatorLocated s).mem ((constants base).base + 208#64 + 0#64)
    rw [BitVec.add_zero]
    exact block_read c pb 208 (by decide)
  have first : Copied 32 0 (generatorLocated s) (copiedX s) :=
    copied _ _ _ readX (block_write c pb gsp 32 (by decide))
  have pc := pb.trans (stored_rights _ _ first.memory)
  have readY : ReadBlock (copiedX s).mem ((copiedX s).readReg64 .x17 + (32#12).zeroExtend 64) := by
    rw [first.table, genAddress]
    change ReadBlock (copiedX s).mem ((constants base).base + 208#64 + 32#64)
    rw [BitVec.add_assoc]
    exact block_read c pc 240 (by decide)
  have second : Copied 64 32 (copiedX s) (copiedY s) :=
    copied _ _ _ readY (block_write c pc (first.sp.trans gsp) 64 (by decide))
  have mod : Located 0x1a9c#64 (copiedY s) (unitLocated s) := located _ _
  have modAddress : (unitLocated s).readReg64 .x17 = (constants base).base := by
    rw [mod.address, second.pc, first.pc, gen.pc, scalar.pc, accepted_pc c yes]
    simp only [constants, BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  have pd := (pc.trans (stored_rights _ _ second.memory)).trans (same_rights mod.memory)
  have readZ : ReadBlock (unitLocated s).mem ((unitLocated s).readReg64 .x17 + (40#12).zeroExtend 64) := by
    rw [modAddress]
    exact block_read c pd 40 (by decide)
  have usp := mod.sp.trans (second.sp.trans (first.sp.trans gsp))
  have unit : Copied 96 40 (unitLocated s) (mulPrepared s) :=
    copied _ _ _ readZ (block_write c pd usp 96 (by decide))
  refine ⟨scalar, gen, first, second, mod, unit, stack, genAddress, modAddress, unit.sp.trans usp,
    ?_, ?_, ?_, pd.trans (stored_rights _ _ unit.memory)⟩
  · rw [unit.pc, mod.pc, second.pc, first.pc, gen.pc, scalar.pc, accepted_pc c yes]
    simp only [BitVec.add_assoc]
    apply congrArg (base + ·)
    decide +kernel
  · exact unit.output.trans (mod.output.trans (second.output.trans (first.output.trans (gen.output.trans
      (scalar.output.trans (gate.output.trans ent.output))))))
  · exact unit.live.trans (mod.live.trans (second.live.trans (first.live.trans (gen.live.trans
      (scalar.live.trans (gate.live.trans ent.live))))))

end Crypto.Secp256k1.PublicKey.ARM64
