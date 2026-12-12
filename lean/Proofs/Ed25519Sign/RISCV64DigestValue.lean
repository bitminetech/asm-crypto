import Proofs.Ed25519Sign.RISCV64RootDigest
import Proofs.Ed25519Sign.RISCV64RootReduce
import Proofs.Ed25519Sign.RISCV64Values

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline
open Crypto.Ed25519.Hash.RISCV64 (NativeCall ScheduledResult)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.Reference (ByteList)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def reduceSlot : Digest.Slot → Reduce.Slot
  | .nonce => .nonce
  | .challenge => .challenge

def Digest.Arguments.ofFrame {root s slot}
    (bytes : Vector UInt8 slot.prefixOffset)
    (value : FrameBytes root s (1360 + slot.prefixOffset) bytes) : Digest.Arguments slot root s :=
  ⟨⟨bytes.toArray⟩, by simp only [ByteArray.size, Vector.size_toArray, slot.prefixWidth], by
    intro i
    have fit : i.val < slot.prefixOffset := by simpa only [ByteArray.size, Vector.size_toArray] using i.isLt
    have h := value ⟨i.val, fit⟩
    have good := getElem!_pos (ByteArray.mk bytes.toArray) i.val i.isLt
    simpa only [workspace, good, ByteArray.getElem_eq_getElem_data] using h⟩

theorem Digest.frameValue {slot base root m n out} {call : NativeCall (Digest.hashBase base)}
    (abi : Digest.ABI slot base root call.cpu) (value : ScheduledResult call m n out) :
    FrameBytes root out (1360 + slot.output)
      (Crypto.Reference.Ed25519HashRFC.reference call.prefixBytes call.message.bytes).2 := by
  unfold FrameBytes
  rw [workspace, ← abi.stack, ← abi.output]
  exact value.digest

theorem Reduce.frameValue {slot base root scope before out}
    (layout : RootLayout base root scope) {call : Crypto.Ed25519.ScalarReduce.RISCV64.Invocation (Reduce.reduceBase base)}
    (abi : Reduce.ABI slot base root call.cpu)
    (value : Crypto.Ed25519.ScalarReduce.RISCV64.Result call out)
    {digest : Vector UInt8 64} (held : FrameBytes root before slot.input digest)
    (memory : ∀ p, scope.protected p → call.cpu.mem.read8 p = before.mem.read8 p) :
    FrameBytes root out slot.output (Crypto.Ed25519.ScalarReduce.reference digest) := by
  have g := Reduce.geometry abi
  have loaded : FrameBytes root call.cpu slot.input digest :=
    held.kept layout (by cases slot <;> decide) (written := fun _ => False) (fun p own _ => memory p own)
      (fun _ _ => not_false)
  have bytes : Crypto.Ed25519.ScalarReduce.RISCV64.inputAt call.cpu = digest := by
    unfold Crypto.Ed25519.ScalarReduce.RISCV64.inputAt
    rw [g.2.1]
    apply Vector.ext
    intro j fit
    by_cases first : j < 32
    · rw [Vector.getElem_append_left first]
      simp only [blockAt, Vector.getElem_ofFn, regionSlice]
      rw [loaded ⟨j, fit⟩, UInt8.ofBitVec_toBitVec]
    · have second : j - 32 < 32 := by change j < 64 at fit; omega
      rw [Vector.getElem_append_right (by omega : j < 32 + 32) (by omega : 32 ≤ j)]
      simp only [blockAt, Vector.getElem_ofFn, regionSlice]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add,
        show 32 + (j - 32) = j by omega, loaded ⟨j, fit⟩, UInt8.ofBitVec_toBitVec]
  have output := value.bytes
  rw [g.2.2, bytes] at output
  exact BytesAt.ofReader output

def digestWrites (slot : Digest.Slot) (root : CPU) (p : Addr) :=
  (regionSlice (rootFrame root) 80 1280).Contains p ∨
    (regionSlice (rootFrame root) (1360 + slot.output) 64).Contains p ∨
    (regionSlice (rootFrame root) (reduceSlot slot).output 32).Contains p

private theorem digestReductionInput (slot : Digest.Slot) :
    (reduceSlot slot).input = 1360 + slot.output := by cases slot <;> rfl

private theorem digestReductionStart (slot : Digest.Slot) :
    stageStart (reduceSlot slot).stage = stageSite slot.stage + 4 := by cases slot <;> rfl

theorem pairedHashReduce {base rootA rootB scopeA scopeB}
    {a : Entry base rootA scopeA} {b : Entry base rootB scopeB}
    {envA : Environment scopeA} {envB : Environment scopeB} {tick events m n s t}
    (left : Progress a envA tick events m s) (right : Progress b envB tick events n t)
    (hashA : Digest.Input base rootA scopeA) (hashB : Digest.Input base rootB scopeB)
    (redA : Reduce.Input base rootA scopeA) (redB : Reduce.Input base rootB scopeB)
    (slot : Digest.Slot) (stack : rootA.reg 2#5 = rootB.reg 2#5)
    (message : rootA.reg 11#5 = rootB.reg 11#5)
    (offset : hashA.message.offset = hashB.message.offset)
    (count : hashA.message.bytes.size = hashB.message.bytes.size)
    (cursorA : Cursor base rootA s (stageStart slot.stage))
    (cursorB : Cursor base rootB t (stageStart slot.stage))
    (argA : Digest.Arguments slot rootA s) (argB : Digest.Arguments slot rootB t) :
    ∃ nextA nextB outA outB tail,
      Progress a envA tick (events ++ tail) nextA outA ∧ Progress b envB tick (events ++ tail) nextB outB ∧
      Cursor base rootA outA (stageSite (reduceSlot slot).stage + 4) ∧
      Cursor base rootB outB (stageSite (reduceSlot slot).stage + 4) ∧
      FrameBytes rootA outA (1360 + slot.output)
        (Crypto.Reference.Ed25519HashRFC.reference argA.bytes hashA.message.bytes).2 ∧
      FrameBytes rootB outB (1360 + slot.output)
        (Crypto.Reference.Ed25519HashRFC.reference argB.bytes hashB.message.bytes).2 ∧
      FrameBytes rootA outA (reduceSlot slot).output
        (Crypto.Ed25519.ScalarReduce.reference (Crypto.Reference.Ed25519HashRFC.reference argA.bytes hashA.message.bytes).2) ∧
      FrameBytes rootB outB (reduceSlot slot).output
        (Crypto.Ed25519.ScalarReduce.reference (Crypto.Reference.Ed25519HashRFC.reference argB.bytes hashB.message.bytes).2) ∧
      (∀ p, scopeA.protected p → ¬digestWrites slot rootA p → outA.mem.read8 p = s.mem.read8 p) ∧
      (∀ p, scopeB.protected p → ¬digestWrites slot rootB p → outB.mem.read8 p = t.mem.read8 p) ∧
      StageFacts s t outA outB tail.length (20000 * hashA.message.bytes.size + 1400000) := by
  obtain ⟨_, _, u, v, front, _, _, _, _, preA, preB, atA, atB, hashAbiA, hashAbiB,
      pfxA, pfxB, msgA, msgB, valueA, valueB, keptA, keptB, first⟩ :=
    pairedDigest left right hashA hashB slot stack message offset count cursorA cursorB argA argB
  have digestA := Digest.frameValue hashAbiA valueA
  have digestB := Digest.frameValue hashAbiB valueB
  rw [pfxA, msgA] at digestA
  rw [pfxB, msgB] at digestB
  have readyA : Cursor base rootA u (stageStart (reduceSlot slot).stage) := by rw [digestReductionStart]; exact atA
  have readyB : Cursor base rootB v (stageStart (reduceSlot slot).stage) := by rw [digestReductionStart]; exact atB
  obtain ⟨nextA, nextB, outA, outB, back, _, _, postA, postB, endA, endB, abiA, abiB,
      scalarA, scalarB, memA, memB, finalA, finalB, second⟩ :=
    pairedReduce preA preB redA redB (reduceSlot slot) stack readyA readyB
  have rA := Reduce.frameValue a.layout abiA scalarA (by rw [digestReductionInput]; exact digestA) memA
  have rB := Reduce.frameValue b.layout abiB scalarB (by rw [digestReductionInput]; exact digestB) memB
  have preserve {root scope} {before intermediate out : CPU} {hash : NativeCall (Digest.hashBase base)}
      {reduce : Crypto.Ed25519.ScalarReduce.RISCV64.Invocation (Reduce.reduceBase base)}
      (layout : RootLayout base root scope) (hashABI : Digest.ABI slot base root hash.cpu)
      (redABI : Reduce.ABI (reduceSlot slot) base root reduce.cpu)
      (hashFrame : ∀ p, scope.protected p → ¬hash.scope.exclusive p → intermediate.mem.read8 p = before.mem.read8 p)
      (redFrame : ∀ p, scope.protected p → ¬(Crypto.Ed25519.ScalarReduce.RISCV64.scopeAt (Reduce.reduceBase base)
          reduce.cpu).exclusive p → out.mem.read8 p = intermediate.mem.read8 p) :
      ∀ p, scope.protected p → ¬digestWrites slot root p → out.mem.read8 p = before.mem.read8 p := by
    intro p owned away
    have g := Digest.geometry hashABI hash.extent
    have g' := Reduce.geometry redABI
    refine (redFrame p owned ?_).trans (hashFrame p owned ?_)
    · rintro (stackHit | outHit)
      · apply away
        left
        have here := g'.1 ▸ stackHit
        have eq : regionSlice (rootFrame root) 1088 272 =
            regionSlice (regionSlice (rootFrame root) 80 1280) 1008 272 := by
          unfold regionSlice
          rw [BitVec.add_assoc]
          rfl
        rw [eq] at here
        exact Crypto.HMACSHA256.regionSlice_inside _ _ _
          (regionSlice_valid (rootFrame root) 80 1280 layout.expand.stack.noWrap
            (by decide : 80 + 1280 ≤ 1952)) (by change 1008 + 272 ≤ 1280; decide) p here
      · exact away (.inr (.inr (g'.2.2 ▸ outHit)))
    · rintro (stackHit | outHit)
      · exact away (.inl (g.1 ▸ stackHit))
      · exact away (.inr (.inl (g.2.2.2.2 ▸ outHit)))
  have retainDigest {root scope} {before out : CPU}
      {reduce : Crypto.Ed25519.ScalarReduce.RISCV64.Invocation (Reduce.reduceBase base)}
      (layout : RootLayout base root scope) (abi : Reduce.ABI (reduceSlot slot) base root reduce.cpu)
      (keeps : ∀ p, scope.protected p → ¬(Crypto.Ed25519.ScalarReduce.RISCV64.scopeAt (Reduce.reduceBase base)
          reduce.cpu).exclusive p → out.mem.read8 p = before.mem.read8 p)
      {digest : Vector UInt8 64} (bytes : FrameBytes root before (1360 + slot.output) digest) :
      FrameBytes root out (1360 + slot.output) digest := by
    apply bytes.kept layout (by cases slot <;> decide) keeps
    intro p here written
    have g := Reduce.geometry abi
    rcases written with first | second
    · exact FrameBytes.apart layout _ 64 1088 272 (by cases slot <;> decide) (by decide)
        (by cases slot <;> decide) here (g.1 ▸ first)
    · exact FrameBytes.apart layout _ 64 (reduceSlot slot).output 32 (by cases slot <;> decide)
        (by cases slot <;> decide) (by cases slot <;> decide) here (g.2.2 ▸ second)
  refine ⟨nextA, nextB, outA, outB, front ++ back,
    by simpa only [List.append_assoc] using postA, by simpa only [List.append_assoc] using postB,
    endA, endB, retainDigest a.layout abiA finalA digestA, retainDigest b.layout abiB finalB digestB,
    rA, rB, preserve a.layout hashAbiA abiA keptA finalA, preserve b.layout hashAbiB abiB keptB finalB, ?_⟩
  rw [List.length_append]
  apply (first.append second).weaken
  have size : Crypto.Ed25519.ScalarReduce.RISCV64.instructionCount ≤ 34368 := by decide +kernel
  omega

#print axioms pairedHashReduce
end Crypto.Ed25519.Sign.RISCV64
