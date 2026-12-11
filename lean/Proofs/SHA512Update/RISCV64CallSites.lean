import Proofs.SHA512Update.RISCV64RefillSail
import Proofs.SHA512Blocks.RISCV64UpdateDispatch
import Proofs.SHA512Blocks.RISCV64Subcall

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.RISCV64.SailPort (validPoly RegisterMachine DecodeProfile ChunkImageDecodeAt polyInstruction)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess ScopedSeedPhase)
open Crypto.SHA512Blocks.RISCV64.Caller (storeCount pointCount countDispatch countCall_effect)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)

inductive BufferSite where
  | refill
  | unaligned

def BufferSite.offset : BufferSite → Nat
  | .refill => 114
  | .unaligned => 256

def BufferSite.delta : BufferSite → Addr
  | .refill => 482#64
  | .unaligned => 340#64

def BufferSite.parcel : BufferSite → Nat
  | .refill => 40
  | .unaligned => 92

def bufferArgs : List Op :=
  [scalar (.add 10 0 8) 2, scalar (.addi 11 8 72#64) 4, scalar (.addi 12 0 1#64) 2]

def BufferSite.callCode (site : BufferSite) := [storeCount, pointCount, countDispatch site.delta]
def BufferSite.argsImage (site : BufferSite) := (update.drop site.parcel).take 3
def BufferSite.callImage (site : BufferSite) := (update.drop (site.parcel + 3)).take 3

def BufferSite.enter (site : BufferSite) (s : CPU) := execute site.callCode (execute bufferArgs s)

theorem BufferSite.args_checked (site : BufferSite) :
    checkFragment site.argsImage 0 bufferArgs = true ∧
      (site.argsImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by cases site <;> decide +kernel

theorem BufferSite.call_checked (site : BufferSite) :
    checkFragment site.callImage 0 site.callCode = true ∧
      (site.callImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by cases site <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem BufferSite.args_decode (site : BufferSite) (s : RegisterMachine) (i : Nat)
    (profile : DecodeProfile s) (index : i < site.argsImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk site.argsImage s i := by
  have image : site.argsImage = BufferSite.refill.argsImage := by cases site <;> decide
  rw [image] at index ⊢
  have size : BufferSite.refill.argsImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode16 (0x8522#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk BufferSite.refill.argsImage[j]!) 0)
  · sail_decode32 (0x04840593#32) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk BufferSite.refill.argsImage[j]!) 1)
  · sail_decode16 (0x4605#16) in s under profile as polyInstruction
      agrees ((fun j => decodeChunk BufferSite.refill.argsImage[j]!) 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem BufferSite.call_decode (site : BufferSite) (s : RegisterMachine) (i : Nat)
    (profile : DecodeProfile s) (index : i < site.callImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk site.callImage s i := by
  have size : site.callImage.length = 3 := by cases site <;> decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · cases site
    · sail_decode16 (0xf4b2#16) in s under profile as polyInstruction
        agrees ((fun j => decodeChunk BufferSite.refill.callImage[j]!) 0)
    · sail_decode16 (0xf4b2#16) in s under profile as polyInstruction
        agrees ((fun j => decodeChunk BufferSite.unaligned.callImage[j]!) 0)
  · cases site
    · sail_decode16 (0x10b0#16) in s under profile as polyInstruction
        agrees ((fun j => decodeChunk BufferSite.refill.callImage[j]!) 1)
    · sail_decode16 (0x10b0#16) in s under profile as polyInstruction
        agrees ((fun j => decodeChunk BufferSite.unaligned.callImage[j]!) 1)
  · cases site
    · sail_decode32 (0x1e2000ef#32) in s under profile as polyInstruction
        agrees ((fun j => decodeChunk BufferSite.refill.callImage[j]!) 2)
    · sail_decode32 (0x154000ef#32) in s under profile as polyInstruction
        agrees ((fun j => decodeChunk BufferSite.unaligned.callImage[j]!) 2)

structure BufferEntry (site : BufferSite) (base : Addr) (s t : CPU) : Prop where
  target : t.pc = base + 608#64
  ret : t.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 16)
  stack : t.reg 2#5 = s.reg 2#5
  context : t.reg 10#5 = s.reg 8#5
  data : t.reg 11#5 = s.reg 8#5 + 72#64
  countPointer : t.reg 12#5 = s.reg 2#5 + 104#64
  count : t.mem.read64 (t.reg 12#5) = 1#64

theorem BufferSite.enter_effect (site : BufferSite) {base s}
    (atSite : s.pc = base + BitVec.ofNat 64 site.offset) : BufferEntry site base s (site.enter s) := by
  let p := execute bufferArgs s
  have stat := countCall_effect p site.delta
  have prior : p.pc = s.pc + 8#64 ∧ p.reg 2#5 = s.reg 2#5 ∧ p.reg 12#5 = 1#64 := by
    simp (config := {decide := true}) [p, bufferArgs, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]
  refine ⟨?_, ?_, stat.stack.trans prior.2.1, ?_, ?_,
    stat.countPointer.trans (congrArg (· + 104#64) prior.2.1), stat.countWord.trans prior.2.2⟩
  · rw [show (site.enter s).pc = _ from stat.target, prior.1, atSite]
    cases site <;> simp only [BufferSite.offset, BufferSite.delta, BitVec.add_assoc] <;> rfl
  · rw [show (site.enter s).reg 1#5 = _ from stat.link, prior.1, atSite]
    cases site <;> simp only [BufferSite.offset, BitVec.add_assoc] <;> rfl
  all_goals
    simp (config := {decide := true}) [BufferSite.enter, BufferSite.callCode, bufferArgs, storeCount,
      pointCount, countDispatch, scalar, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg]

theorem BufferSite.enter_borrowed (site : BufferSite) {scope : BorrowScope} {s : CPU}
    (args : SegmentAccess site.argsImage bufferArgs s (execute bufferArgs s))
    (call : SegmentAccess site.callImage site.callCode (execute bufferArgs s) (site.enter s)) :
    ScopedSeedPhase scope s (site.enter s) :=
  (ScopedSeedPhase.segment args site.args_checked.1 site.args_checked.2 site.args_decode).trans
    (ScopedSeedPhase.segment call site.call_checked.1 site.call_checked.2 site.call_decode)

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.SHA512Blocks.RISCV64 (Subcall returned)

private def bufferInputs : List Crypto.RISCV64.Reg := [0, 2, 8]
private def argsKnown := (publicPath bufferArgs bufferInputs).getD []
private def callKnown (site : BufferSite) := (publicPath site.callCode argsKnown).getD []

theorem BufferSite.compression_matched (site : BufferSite) {a b : BorrowScope} {s t : CPU}
    (argsS : SegmentAccess site.argsImage bufferArgs s (execute bufferArgs s))
    (argsT : SegmentAccess site.argsImage bufferArgs t (execute bufferArgs t))
    (callS : SegmentAccess site.callImage site.callCode (execute bufferArgs s) (site.enter s))
    (callT : SegmentAccess site.callImage site.callCode (execute bufferArgs t) (site.enter t))
    (left : Subcall (site.enter s) 1#64) (right : Subcall (site.enter t) 1#64)
    (rightsS : ScopedPermissions a s.mem) (rightsT : ScopedPermissions b t.mem)
    (same : PublicFlow bufferInputs s t) :
    ∃ events,
      BorrowedSailTrace a.protected s events (returned (site.enter s) 1) ∧
      BorrowedSailTrace b.protected t events (returned (site.enter t) 1) ∧
      events.length ≤ 16470 := by
  have argsFlow : publicPath bufferArgs bufferInputs = some argsKnown := by decide +kernel
  have callFlow : publicPath site.callCode argsKnown = some (callKnown site) := by
    cases site <;> decide +kernel
  have subset : ∀ r : Crypto.RISCV64.Reg, r ∈ ([0, 2, 10, 11, 12] : List Crypto.RISCV64.Reg) →
      r ∈ callKnown site := by cases site <;> decide +kernel
  obtain ⟨_, argsA, argsB, afterArgs, argsCount⟩ := borrowedSegment_matchedPublic_count
    argsS argsT rightsS rightsT site.args_checked.1 site.args_checked.2 site.args_decode argsFlow same
  obtain ⟨_, callA, callB, afterCall, callCount⟩ := borrowedSegment_matchedPublic_count
    callS callT (rightsS.preserved argsA.permissions) (rightsT.preserved argsB.permissions)
    site.call_checked.1 site.call_checked.2 site.call_decode callFlow afterArgs
  have frontA := argsA.append callA
  have frontB := argsB.append callB
  obtain ⟨_, runA, runB, cost⟩ := left.publicTrace right
    (rightsS.preserved frontA.permissions) (rightsT.preserved frontB.permissions)
    ⟨afterCall.pc, fun r h => afterCall.regs r (subset r h)⟩
  refine ⟨_, frontA.append runA, frontB.append runB, ?_⟩
  simp only [List.length_append, argsCount, callCount]
  have count : bufferArgs.length + site.callCode.length + (16400 * (1#64).toNat + 64) = 16470 := by
    cases site <;> decide +kernel
  omega

end Crypto.SHA512Update.RISCV64
