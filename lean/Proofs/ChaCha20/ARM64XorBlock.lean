import Proofs.ChaCha20.ARM64XorCalls
import Proofs.ChaCha20.ARM64XorLoop

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce)

def streamKey (cpu : Arm64.State) : Address := cpu.readReg64 .x19
def streamNonce (cpu : Arm64.State) : Address := cpu.readReg64 .x20
def streamCounter (cpu : Arm64.State) : UInt32 := UInt32.ofBitVec (cpu.readReg32 .x21)
def remainingBytes (cpu : Arm64.State) : Nat := (cpu.readReg64 .x24).toNat

def prepareBlock (cpu : Arm64.State) : Arm64.State :=
  execute callBlock (runDecoded blockArgs cpu)

def runIterationBlock (cpu : Arm64.State) : Arm64.State := runBlock (prepareBlock cpu)

structure IterationBlockEntry (cpu : Arm64.State) : Prop where
  live : cpu.status = .Running
  aligned : cpu.spAligned = true
  stackRead : ∀ i < 4, cpu.mem.canRead (frameBase cpu + BitVec.ofNat 64 (8 * i)) 8 = true
  stackWrite : ∀ i < 4, cpu.mem.canWrite (frameBase cpu + BitVec.ofNat 64 (8 * i)) 8 = true
  keyRead : ∀ i < 8, cpu.mem.canRead (wordAddress (streamKey cpu) i) 4 = true
  nonceRead : ∀ i < 3, cpu.mem.canRead (wordAddress (streamNonce cpu) i) 4 = true
  keySeparate : ∀ i < 32, 32 ≤ (streamKey cpu + BitVec.ofNat 64 i - frameBase cpu).toNat
  nonceSeparate : ∀ i < 12, 32 ≤ (streamNonce cpu + BitVec.ofNat 64 i - frameBase cpu).toNat
  streamWrite : ∀ i < 16, cpu.mem.canWrite (wordAddress cpu.sp i) 4 = true

def xorNonvolatile (cpu : Arm64.State) : Fin 12 → Address :=
  fun i => cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))

structure IterationBlockResult (cpu out : Arm64.State) : Prop where
  output : readBytes out.mem cpu.sp 64 =
    Crypto.Reference.chacha20Block (readBytes cpu.mem (streamKey cpu) 32) (streamCounter cpu)
      (readBytes cpu.mem (streamNonce cpu) 12)
  returns : out.pc = cpu.pc + 20#64
  stack : out.sp = cpu.sp
  running : out.status = cpu.status
  saves : xorNonvolatile out = xorNonvolatile cpu
  exterior : ∀ a, 32 ≤ (a - frameBase cpu).toNat → 64 ≤ (a - cpu.sp).toNat →
    out.mem.cells a = cpu.mem.cells a
  readable : ∀ a n, cpu.mem.canRead a n = true → out.mem.canRead a n = true
  writable : ∀ a n, out.mem.canWrite a n = cpu.mem.canWrite a n

private theorem prepared (cpu : Arm64.State) :
    let out := prepareBlock cpu
    key out = streamKey cpu ∧ nonce out = streamNonce cpu ∧
    UInt32.ofBitVec (counter out) = streamCounter cpu ∧ destination out = cpu.sp ∧
    out.sp = cpu.sp ∧ out.mem = cpu.mem ∧ out.status = cpu.status ∧
    out.readReg64 .lr = cpu.pc + 20#64 ∧ xorNonvolatile out = xorNonvolatile cpu := by
  rw [prepareBlock, block_args_effect, enter_block]
  have registers : ∀ i : Fin 12,
      BitVec.ofNat 5 (18 + i.val) ≠ 0#5 ∧ BitVec.ofNat 5 (18 + i.val) ≠ 1#5 ∧
      BitVec.ofNat 5 (18 + i.val) ≠ 2#5 ∧ BitVec.ofNat 5 (18 + i.val) ≠ 3#5 ∧
      BitVec.ofNat 5 (18 + i.val) ≠ 30#5 ∧ BitVec.ofNat 5 (18 + i.val) ≠ 31#5 := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try solve
      | simp (config := { decide := true }) [installBlockArgs, key, nonce, counter, destination,
          streamKey, streamNonce, streamCounter, Arm64.State.readReg32, Arm64.State.writeReg32,
          Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.lr, BitVec.add_assoc]
      | rfl
  · funext i
    obtain ⟨h0, h1, h2, h3, h30, h31⟩ := registers i
    simp [installBlockArgs, xorNonvolatile, Arm64.State.writeReg32, Arm64.Reg.lr,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, h0, h1, h2, h3, h30, h31]

attribute [local irreducible] runBlock prepareBlock

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem iteration_block_effect (cpu : Arm64.State) (admitted : IterationBlockEntry cpu) :
    IterationBlockResult cpu (runIterationBlock cpu) ∧ BlockEntry (prepareBlock cpu) := by
  let input := prepareBlock cpu
  let out := runBlock input
  obtain ⟨k, n, c, dst, stack, memory, live, link, regs⟩ := prepared cpu
  change key input = streamKey cpu at k
  change nonce input = streamNonce cpu at n
  change UInt32.ofBitVec (counter input) = streamCounter cpu at c
  change destination input = cpu.sp at dst
  change input.sp = cpu.sp at stack
  change input.mem = cpu.mem at memory
  change input.status = cpu.status at live
  change input.readReg64 .lr = cpu.pc + 20#64 at link
  change xorNonvolatile input = xorNonvolatile cpu at regs
  have base : frameBase input = frameBase cpu := by
    unfold frameBase
    exact congrArg (· - 32#64) stack
  have entry : BlockEntry input := by
    refine ⟨live.trans admitted.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Arm64.State.spAligned, stack] using admitted.aligned
    · simpa only [memory, base] using admitted.stackRead
    · simpa only [memory, base] using admitted.stackWrite
    · simpa only [memory, k] using admitted.keyRead
    · simpa only [memory, n] using admitted.nonceRead
    · simpa only [k, base] using admitted.keySeparate
    · simpa only [n, base] using admitted.nonceSeparate
    · simpa only [memory, dst] using admitted.streamWrite
  have block : BlockResult input out := block_serial input entry
  change IterationBlockResult cpu out ∧ BlockEntry input
  refine ⟨⟨?_, block.returns.trans link, block.stack.trans stack, block.running.trans admitted.live.symm, ?_, ?_, ?_, ?_⟩, entry⟩
  · simpa only [dst, memory, k, c, n] using block.output
  · trans xorNonvolatile input
    · funext i
      exact congrFun block.savedRegisters ⟨i.val, by have := i.isLt; omega⟩
    · exact regs
  · intro a away outAway
    rw [← memory]
    exact block.exterior a (by simpa only [base] using away) (by simpa only [dst] using outAway)
  · intro a z readable
    exact block.canRead a z (by simpa only [memory] using readable)
  · intro a z
    exact (block.canWrite a z).trans (congrArg (fun m : Arm64.Memory => m.canWrite a z) memory)

theorem iteration_block (cpu : Arm64.State) (admitted : IterationBlockEntry cpu) :
    IterationBlockResult cpu (runIterationBlock cpu) := (iteration_block_effect cpu admitted).1

theorem iteration_block_entry (cpu : Arm64.State) (admitted : IterationBlockEntry cpu) :
    BlockEntry (prepareBlock cpu) := (iteration_block_effect cpu admitted).2

end Crypto.ChaCha20.ARM64
