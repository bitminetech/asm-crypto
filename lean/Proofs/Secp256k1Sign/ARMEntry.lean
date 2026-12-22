import Proofs.Secp256k1Sign.ARMInput
import Proofs.Secp256k1ECDH.ARMEntry

namespace Crypto.Secp256k1.Sign.ARM64
open ECDH.ARM64 (Reads run_append)
open SignImage.ARM64 (instructions)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.Secp256k1.PublicKey (orderWords valid)

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside writeWords_canRead decodedEvents)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals enter_caller
  checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.P256.PointLoad.ARM64 (Readable Writable limbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

set_option maxRecDepth 42000
set_option maxHeartbeats 1200000


def pointers : List Instr :=
  [move .x19 .x0, move .x20 .x1, move .x21 .x2, .adr false .x25 0x1804, .adr false .x26 0x1868]

def opening := callerEnter 1008 ++ pointers
def prefixCode := (opening ++ loadInput .key) ++ gate
def closing := callerLeave 1008

theorem entry_bytes (os) : span os 0 31 = prefixCode := by cases os <;> decide +kernel
theorem closing_bytes (os) : span os 362 8 = closing := by cases os <;> decide +kernel

def frame (s : State) : Region := stackRegion s.sp 1104
def spills (s : State) : Region := regionSlice (frame s) 1008 96
def input (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def orderPool (base : BitVec 64) : Region := ⟨base + 0x1898#64, 32⟩
def inputValue (s : State) := digestValue (digestAt s.mem (s.readReg64 .x0))

structure Initial (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  inputRead : Readable s.mem (input s)
  frameRead : Readable s.mem (frame s)
  frameWrite : Writable s.mem (frame s)
  table : Readable s.mem (orderPool base)
  frameInput : (frame s).Disjoint (input s)
  frameTable : (frame s).Disjoint (orderPool base)
  orderLiteral : readLimbs s.mem (orderPool base).base = orderWords

def framed (s : State) := runDecoded (callerEnter 1008) s

theorem spills_base (s : State) : (spills s).base = s.sp - 96#64 := by
  unfold spills frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

structure Framed (s t : State) : Prop where
  pc : t.pc = s.pc + 32#64
  stack : t.sp = s.sp - 1104#64
  input : t.readReg64 .x0 = s.readReg64 .x0
  output : t.readReg64 .x1 = s.readReg64 .x1
  shared : t.readReg64 .x2 = s.readReg64 .x2
  memory : t.mem = frameMem s 96#64
  live : t.status = s.status

theorem entry_spill_grant {base : BitVec 64} {s : State} (c : Initial base s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have within : 1008 + 8 * i.val + 8 ≤ (frame s).bytes := by
    change 1008 + 8 * i.val + 8 ≤ 1104
    have := i.isLt
    omega
  have permission := caller_region_write _ _ c.frameWrite.valid c.frameWrite.write _ _ within
  have spillsAddress : (frame s).base + 1008#64 = s.sp - 96#64 := spills_base s
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at permission
  change s.mem.canWrite ((frame s).base + 1008#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at permission
  rwa [spillsAddress] at permission

theorem framed_effect {base : BitVec 64} {s : State} (c : Initial base s) : Framed s (framed s) := by
  unfold framed
  rw [enter_caller _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
  constructor
  · simp [reserveLocals, enteredState, State.advancePC, State.setPC, BitVec.add_assoc]
  · change s.sp - 96#64 - 1008#64 = _
    bv_omega
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem framed_outside {base : BitVec 64} {s : State} (c : Initial base s) (p : BitVec 64)
    (outside : ¬(frame s).Contains p) : (framed s).mem.cells p = s.mem.cells p := by
  have fit : 1008 + 96 ≤ (frame s).bytes := by change 1104 ≤ 1104; decide
  have span := regionSlice_valid (frame s) 1008 96 c.frameRead.valid fit
  have away := caller_outside_delta _ span p (fun h => outside
    (regionSlice_inside _ _ _ c.frameRead.valid fit p h))
  rw [show (regionSlice (frame s) 1008 96).base = s.sp - 96#64 from spills_base s] at away
  rw [(framed_effect c).memory, frameMem]
  exact writeWords_outside _ _ _ 12 p away


def pointed (s : State) := runDecoded pointers (framed s)
def tested (s : State) := runDecoded prefixCode s

structure Pointed (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 52#64
  key : t.readReg64 .x19 = s.readReg64 .x0
  hash : t.readReg64 .x20 = s.readReg64 .x1
  output : t.readReg64 .x21 = s.readReg64 .x2
  prime : t.readReg64 .x25 = base + 0x1830#64
  table : loadAt t = (orderPool base).base
  memory : t.mem = (framed s).mem
  stack : t.sp = s.sp - 1104#64
  live : t.status = .Running

private theorem pointer_effect (base : BitVec 64) (q : State) (pc : q.pc = base + 32#64) :
    let t := runDecoded pointers q
    t.pc = base + 52#64 ∧ t.readReg64 .x19 = q.readReg64 .x0 ∧
      t.readReg64 .x20 = q.readReg64 .x1 ∧ t.readReg64 .x21 = q.readReg64 .x2 ∧
      t.readReg64 .x25 = base + 0x1830#64 ∧ loadAt t = (orderPool base).base ∧
      t.mem = q.mem ∧ t.sp = q.sp ∧ t.status = q.status := by
  simp (config := {decide := true}) [pointers, move, runDecoded, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    Reg.xzr, loadAt, orderPool, BitVec.add_assoc, pc]

attribute [local irreducible] runDecoded framed pointed

theorem pointed_effect {base : BitVec 64} {s : State} (c : Initial base s) :
    Pointed base s (pointed s) := by
  have prev := framed_effect c
  have first : (framed s).pc = base + 32#64 := by rw [prev.pc,c.pc]
  obtain ⟨pc, key, hash, out, prime, n, mem, sp, live⟩ := pointer_effect base (framed s) first
  unfold pointed
  exact ⟨pc, key.trans prev.input, hash.trans prev.output, out.trans prev.shared,
    prime, n, mem, sp.trans prev.stack, live.trans (prev.live.trans c.live)⟩

theorem frame_can_read {base : BitVec 64} {s : State} (c : Initial base s) (p : BitVec 64) (n : Nat)
    (allowed : s.mem.canRead p n = true) : (framed s).mem.canRead p n = true := by
  rw [(framed_effect c).memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ allowed

theorem pointed_ready {base : BitVec 64} {s : State} (c : Initial base s) :
    Ready (pointed s) ∧ Reads (pointed s).mem ((pointed s).readReg64 .x19) := by
  have ptr := pointed_effect c
  have same p (inside : (orderPool base).Contains p) : (framed s).mem.cells p = s.mem.cells p :=
    framed_outside c p (fun near => c.frameTable p ⟨near, inside⟩)
  refine ⟨⟨ptr.live, ?_, ?_⟩, ?_⟩
  · intro i
    rw [ptr.table, ptr.memory]
    apply frame_can_read c
    exact caller_region_read _ _ c.table.valid c.table.read _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  · rw [ptr.table, ptr.memory]
    have hold := read_limbs_on c.table.valid same 0 (by change 32 ≤ 32; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hold
    exact hold.trans c.orderLiteral
  · intro i
    rw [ptr.key, ptr.memory]
    apply frame_can_read c
    exact caller_region_read _ _ c.inputRead.valid c.inputRead.read _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)

theorem original_key {base : BitVec 64} {s : State} (c : Initial base s) :
    digestValue (digestAt (pointed s).mem ((pointed s).readReg64 .x19)) = inputValue s := by
  rw [(pointed_effect c).key, (pointed_effect c).memory]
  unfold inputValue digestValue digestAt
  change EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets (framed s).mem (s.readReg64 .x0) 32) =
    EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets s.mem (s.readReg64 .x0) 32)
  apply congrArg EthLib.Base.ByteOrder.ofBE
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro i hi
  have h := Crypto.ARM64.Imported.caller_region_contains_offset (input s) c.inputRead.valid i (List.mem_range.mp hi)
  have held := framed_outside c _ (fun hit => c.frameInput _ ⟨hit, h⟩)
  exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ held)

structure Decision (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + (if valid (inputValue s) then 124#64 else 1448#64)
  code : t.readReg64 .x0 = 4#64
  value : (limbs t).value = inputValue s
  memory : t.mem = (framed s).mem
  stack : t.sp = s.sp - 1104#64
  live : t.status = .Running
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 →
    t.readReg64 (.gpr i) = (pointed s).readReg64 (.gpr i)

private theorem load_save (u : State) (i : BitVec 5) (low : 18#5 ≤ i) :
    (loaded .key u).readReg64 (.gpr i) = u.readReg64 (.gpr i) := by
    have h9 : i ≠ 9#5 := by intro e; subst i; contradiction
    have h10 : i ≠ 10#5 := by intro e; subst i; contradiction
    have h11 : i ≠ 11#5 := by intro e; subst i; contradiction
    have h12 : i ≠ 12#5 := by intro e; subst i; contradiction
    simp [loaded, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
      Reg.x9, Reg.x10, Reg.x11, Reg.x12, h9, h10, h11, h12, h9.symm, h10.symm, h11.symm, h12.symm]

private theorem on_key {base : BitVec 64} {s u : State} (ptr : Pointed base s u) (ready : Ready u)
    (key : Reads u.mem (u.readReg64 .x19))
    (orig : digestValue (digestAt u.mem (u.readReg64 .x19)) = inputValue s)
    (pre : u = pointed s) :
    Decision base s (runDecoded gate (runDecoded (loadInput .key) u)) := by
  rw [load_effect .key _ key]
  let a := loaded .key u
  have order : loadAt a = loadAt u := loaded_order _ _
  have g := test_scalar a (by rw [order]; exact ready.readable) (by rw [order]; exact ready.table)
  have v : (limbs a).value = inputValue s := by
    unfold a
    rw [loaded_limbs, Crypto.Kzg.FrFromDigest.digest_words_value]
    exact orig
  refine ⟨?_, g.status, ?_, g.memory.trans ptr.memory, g.stack.trans ptr.stack,
    g.live.trans ptr.live, ?_⟩
  · have first : a.pc = u.pc + 24#64 := rfl
    rw [g.pc, v, first, ptr.pc]
    split <;> simp [BitVec.add_assoc]
  · rw [g.scalar,v]
  · intro i low high
    exact (g.saved i low high).trans ((load_save u i low).trans (congrArg (fun z : State => z.readReg64 (.gpr i)) pre))

theorem decision {base : BitVec 64} {s : State} (c : Initial base s) : Decision base s (tested s) := by
  obtain ⟨ready,key⟩ := pointed_ready c
  have result := on_key (pointed_effect c) ready key (original_key c) rfl
  rw [tested, prefixCode, run_append, run_append, opening, run_append]
  unfold pointed framed at result
  exact result

end Crypto.Secp256k1.Sign.ARM64
