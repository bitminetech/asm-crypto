import Proofs.Ed25519PointMul.ARM64Snapshot

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_outside writeWords_byte)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open Crypto.Ed25519.PointDouble (fromBytes)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PublicKey (neutralWordValue)
open Crypto.Ed25519.PublicKey.ARM64 (observeDecoded)

def neutralCoordBase (s : Arm64.State) (i : Nat) := s.readReg64 .x15 + BitVec.ofNat 64 (32 * i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem neutralCoordinate_effect (s : Arm64.State) (i : Fin 4)
    (write : ∀ j : Fin 4, s.mem.canWrite (neutralCoordBase s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    let out := runDecoded (neutralCoordinate i.val) s
    out.mem = writeWords s.mem (neutralCoordBase s i.val) (fun j => neutralWordValue (4 * i.val + j)) 4 ∧
      out.readReg64 .x15 = s.readReg64 .x15 ∧ out.sp = s.sp ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.readReg64 .x19 = s.readReg64 .x19 ∧
      out.pc = s.pc + 16#64 ∧ out.status = s.status := by
  have w0 := write 0
  have w1 := write 1
  have w2 := write 2
  have w3 := write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) :=
    (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  have values : ∀ k : Fin 4,
      neutralWordValue (4 * k.val) = (if k.val = 1 ∨ k.val = 2 then 1#64 else 0#64) ∧
      neutralWordValue (4 * k.val + 1) = 0#64 ∧ neutralWordValue (4 * k.val + 2) = 0#64 ∧
      neutralWordValue (4 * k.val + 3) = 0#64 := by decide +kernel
  obtain ⟨v0, v1, v2, v3⟩ := values i
  simp (config := {decide := true}) [neutralCoordBase, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at w0 w1 w2 w3
  by_cases value : i.val = 1 ∨ i.val = 2 <;>
    simp (config := {decide := true}) [neutralCoordinate, neutralCoordBase, writeWords,
      runDecoded, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.execMoveWide,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.writeSized,
      off, w0, w1, w2, w3, BitVec.add_assoc, value, v0, v1, v2, v3]


def neutralMemory (s : State) (n : Nat) : Arm64.Memory :=
  writeWords (copyMemory s 4) (s.sp - 480#64) neutralWordValue (4 * n)

structure NeutralPrefix (s out : State) (n : Nat) : Prop where
  pc : out.pc = s.pc + BitVec.ofNat 64 (140 + 16 * n)
  live : out.status = s.status
  stack : out.sp = s.sp - 480#64
  target : out.readReg64 .x15 = out.sp
  result : out.readReg64 .x19 = s.readReg64 .x2
  scalar : out.readReg64 .x20 = s.readReg64 .x0
  mem : out.mem = neutralMemory s n

private theorem neutral_decode : ∀ i : Fin 4,
    checkStraightLine pointMulProgram (140 + 16 * i.val) (neutralCoordinate i.val) = true :=
  by decide +kernel

theorem neutralAddress (s : State) (i : Nat) :
    s.sp - 480#64 + BitVec.ofNat 64 i = (stackRegion s).base + BitVec.ofNat 64 (736 + i) := by
  unfold stackRegion
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

private theorem neutralChunk {s t : State} {n : Nat} (prior : NeutralPrefix s t n) :
    writeWords t.mem (neutralCoordBase t n) (fun j => neutralWordValue (4 * n + j)) 4 =
      neutralMemory s (n+1) := by
  rw [prior.mem]
  unfold neutralCoordBase neutralMemory
  rw [prior.target, prior.stack, show 4 * (n+1) = 4 * n+1+1+1+1 by omega]
  simp only [writeWords, BitVec.add_assoc, ← BitVec.ofNat_add]
  have a0 : 32 * n = 8*(4 * n) := by omega
  have a1 : 32 * n+8 = 8*(4 * n+1) := by omega
  have a2 : 32 * n+16 = 8*(4 * n+1+1) := by omega
  have a3 : 32 * n+24 = 8*(4 * n+1+1+1) := by omega
  rw [a1, a2, a3, a0]
  simp only [Nat.mul_zero, Nat.add_zero, show 4*n+1+1 = 4*n+2 by omega, show 4*n+1+1+1 = 4*n+3 by omega]

def neutralEvents (pc sp dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, dst + 16#64, 8⟩, ⟨true, dst + 24#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem neutralObservations (s : State) (i : Fin 4)
    (write : ∀ j : Fin 4, s.mem.canWrite (neutralCoordBase s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    observeDecoded (neutralCoordinate i.val) s = neutralEvents s.pc s.sp (neutralCoordBase s i.val) := by
  have w0 := write 0
  have w1 := write 1
  have w2 := write 2
  have w3 := write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) :=
    (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [neutralCoordBase, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at w0 w1 w2 w3
  by_cases value : i.val = 1 ∨ i.val = 2 <;>
    simp (config := {decide := true}) [neutralEvents, observeDecoded, instructionObservation, dataAccesses,
      neutralCoordinate, neutralCoordBase, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.execMoveWide, Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.writeSized,
      off, w0, w1, w2, w3, BitVec.add_assoc, value]

def neutralTrace (pc sp point : Word) : Nat → List InstructionObservation
  | 0 => copyTrace pc sp point 4
  | n + 1 => neutralTrace pc sp point n ++
    neutralEvents (pc + BitVec.ofNat 64 (140 + 16 * n)) (sp - 480#64)
      (sp - 480#64 + BitVec.ofNat 64 (32 * n))

set_option maxHeartbeats 1700000 in
theorem neutralReplay {base : Word} (c : Invocation base) (n : Nat) (bound : n ≤ 4) :
    ∃ t events, LinkedExecution (image base) c.cpu events t ∧ events.length = 35 + 4 * n ∧ NeutralPrefix c.cpu t n ∧ events = neutralTrace c.cpu.pc c.cpu.sp (inputPoint c.cpu).base n := by
  induction n with
  | zero =>
    obtain ⟨t, events, path, count, h, trace⟩ := copyReplay c 4 (by decide)
    refine ⟨t, events, path, count, ⟨h.pc, h.live, h.stack, h.target, h.result, h.scalar, ?_⟩, trace⟩
    change t.mem = writeWords (copyMemory c.cpu 4) (c.cpu.sp - 480#64) neutralWordValue 0
    rw [writeWords]
    exact h.mem
  | succ n ih =>
    obtain ⟨t, priorEvents, priorPath, priorCount, prior, priorTrace⟩ := ih (by omega)
    let i : Fin 4 := ⟨n, by omega⟩
    have grant (j : Fin 4) : t.mem.canWrite (neutralCoordBase t i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
      unfold neutralCoordBase
      rw [prior.target, prior.stack, BitVec.add_assoc, ← BitVec.ofNat_add, neutralAddress]
      exact keepsWritable priorPath _ _ (caller_region_write _ _ (stackFits c) c.stackWrite _ _
        (by change 736 + (32 * n + 8 * j.val) + 8 ≤ 1216; have := j.isLt; omega))
    have effect := neutralCoordinate_effect t i grant
    have pc : t.pc = base + BitVec.ofNat 64 (140 + 16 * n) := prior.pc.trans (by rw [c.entry])
    obtain ⟨lastEvents, step, stepCount, stepTrace⟩ := localFragment_exact (neutral_decode i) pc
      (priorPath.keeps_code c.wrapper) (effect.2.2.2.2.2.2.trans (prior.live.trans c.running))
    refine ⟨_, _, priorPath.append step, ?_, ⟨?_, effect.2.2.2.2.2.2.trans prior.live,
      effect.2.2.1.trans prior.stack, effect.2.1.trans (prior.target.trans effect.2.2.1.symm),
      effect.2.2.2.2.1.trans prior.result, effect.2.2.2.1.trans prior.scalar, effect.1.trans (neutralChunk prior)⟩, ?_⟩
    · rw [List.length_append, priorCount, stepCount]
      change 35 + 4 * n + 4 = 35 + 4*(n+1)
      omega
    · rw [effect.2.2.2.2.2.1, prior.pc, BitVec.add_assoc]
      congr 1
      rw [← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add]
      congr 1

    · rw [neutralTrace, priorTrace, stepTrace, neutralObservations t i grant, neutralCoordBase,
        prior.pc, prior.target, prior.stack]

def neutralBytes : PointBytes := Vector.ofFn fun j => if j.val = 32 ∨ j.val = 64 then 1 else 0

theorem neutralBinding {s t : State} {n : Nat} (h : NeutralPrefix s t n) (count : n = 4) :
    pointAt t t.sp = neutralBytes := by
  subst n
  apply Vector.ext
  intro j hj
  let word := j / 8
  let byte : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have address : s.sp - 480#64 + BitVec.ofNat 64 (8 * word) + BitVec.ofNat 64 byte.val =
      s.sp - 480#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1
    exact congrArg (BitVec.ofNat 64) (Nat.div_add_mod j 8)
  have written := writeWords_byte (copyMemory s 4) (s.sp-480#64)
    neutralWordValue 16 word byte (by dsimp [word]; omega) (by decide)
  rw [address] at written
  simp only [pointAt, neutralBytes, Vector.getElem_ofFn, h.stack, h.mem]
  rw [show neutralMemory s 4 = writeWords (copyMemory s 4) (s.sp-480#64) neutralWordValue 16 from rfl, written]
  exact (show ∀ k : Fin 128, UInt8.ofBitVec ((neutralWordValue (k.val / 8)).extractLsb' (8 * (k.val % 8)) 8) =
    (if k.val = 32 ∨ k.val = 64 then 1 else 0) by decide +kernel) ⟨j, hj⟩

private theorem neutralCoordinates : fromBytes neutralBytes = ⟨0, 1, 1, 0⟩ := by
  have coords : (Crypto.Ed25519.PointEncode.fields neutralBytes).point = ⟨0, 1, 1, 0⟩ :=
    by decide +kernel
  rw [PointDouble.fromBytes_fields, coords]
  simp [PointDouble.fromNat]

theorem neutralValid : WellFormed neutralBytes := by
  rw [PointDouble.formed_iff, neutralCoordinates]
  simp [PointDouble.Extended.WellFormed, PointDouble.Extended.affine, PointDouble.OnCurve]

theorem neutralAffine : (fromBytes neutralBytes).affine = (0, 1) := by
  rw [neutralCoordinates]
  simp [PointDouble.Extended.affine]

end Crypto.Ed25519.PointMul.ARM64
