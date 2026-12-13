import Proofs.Poly1305Blocks

open Crypto.Baseline
open Crypto.Reference (poly1305Emit)
open EthLib.Cryptography.ChaCha20Poly1305
  (Key Nonce clampR macData poly1305 poly1305Key)

namespace Crypto.Poly1305

example (r h : Nat) (data : ByteArray) (pad : Bool) (out : Nat) :
    BlocksRefines r h data pad out ↔
      out % (2 ^ 130 - 5) =
        absorb r h (paddedBlocks data pad) % (2 ^ 130 - 5) := Iff.rfl

example (r h out : Nat) (pad : Bool)
    (result : BlocksRefines r h ByteArray.empty pad out) :
    out % (2 ^ 130 - 5) = h % (2 ^ 130 - 5) :=
  blocks_empty _ _ _ _ result

example (key : Key) (m : ByteArray) (out : Nat) (aligned : m.size % 16 = 0)
    (result : BlocksRefines (clampR key) 0 m true out) :
    poly1305Emit out (keyAddend key) = poly1305 key m :=
  blocks_full_mac key m out aligned result

example (key : Key) (m tail : ByteArray) (h out : Nat) (aligned : m.size % 16 = 0)
    (nonempty : 0 < tail.size) (short : tail.size < 16)
    (full : BlocksRefines (clampR key) 0 m true h)
    (partialTail : BlocksRefines (clampR key) h (macTail tail) false out) :
    poly1305Emit out (keyAddend key) = poly1305 key (m ++ tail) :=
  blocks_partial_mac key m tail h out aligned nonempty short full partialTail

example (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray) (a b out : Nat)
    (aadStep : BlocksRefines (clampR (poly1305Key key nonce)) 0 aad true a)
    (cipherStep : BlocksRefines (clampR (poly1305Key key nonce)) a ciphertext true b)
    (lengthStep : BlocksRefines (clampR (poly1305Key key nonce)) b (aeadLengthBlock aad ciphertext) true out) :
    poly1305Emit out (keyAddend (poly1305Key key nonce)) =
      poly1305 (poly1305Key key nonce) (macData aad ciphertext) :=
  blocks_aead key nonce aad ciphertext a b out aadStep cipherStep lengthStep

namespace ARM64

example : Stateless.Equal poly1305_blocks.requirements := poly1305_blocks.equal

example {base} (c : BlocksInvocation base) :
    (blocksStateRegion c.cpu).base = c.cpu.readReg64 .x0 ∧
    (blocksStateRegion c.cpu).bytes = 64 ∧
    (blocksDataRegion c.cpu).base = c.cpu.readReg64 .x1 ∧
    (blocksDataRegion c.cpu).bytes = blocksInputCount c.cpu ∧
    (blocksControlRegion c.cpu).base = c.cpu.readReg64 .x2 ∧
    (blocksControlRegion c.cpu).bytes = 16 ∧
    (blocksStackRegion c.cpu).bytes = 16 ∧
    blocksInputCount c.cpu ≤ c.dataCapacity ∧
    blocksSpecification.stepBound c = 90 * blocksInputCount c.cpu + 12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.dataFits, rfl⟩

open Crypto.ARM64.Imported

example {base} (c : BlocksInvocation base) (out : Crypto.ARM64.CallFrame.State)
    (r : blocksSpecification.result c out) :
    out.cpu.readReg64 .x0 = 0#64 ∧ out.cpu.pc = c.cpu.readReg64 .lr ∧
    out.cpu.sp = c.cpu.sp ∧ out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18 ∧
    out.cpu.vregs = c.cpu.vregs ∧ out.fpcr = c.fpcr ∧
    nativeAccumulator c out.cpu < 4 * (2 ^ 64) ^ 2 + 2 ^ 64 ∧
    (∀ p, (blocksScope base c.cpu).protected p → ¬(blocksStackRegion c.cpu).Contains p →
      ¬(blocksAccumulatorRegion c.cpu).Contains p → out.cpu.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.1.status, r.1.returns, r.1.abi.stack, r.1.abi.x18_to_x30 ⟨18, by decide⟩ (by decide),
    r.1.abi.vectors, r.2, r.1.reduced, r.1.unchanged⟩

example {base scope} {env : BorrowEnvironment scope (fun _ => True)} {hardware ambient before trace out}
    (run : FramedInitSchedule (blocksImage base) env hardware ambient 0 before trace out)
    (scalar : ∀ op s t, localInstruction op = true → hardware op s t → t.fpcr = s.fpcr)
    (ambientFrames : ∀ n s, (ambient n s).fpcr = s.fpcr) :
    out.fpcr = before.fpcr :=
  blocks_preservesFPCR run scalar ambientFrames

example {base} (c : BlocksInvocation base) :
    blocksInputCount c.cpu = ((c.cpu.mem).read64 (c.cpu.readReg64 .x2)).toNat ∧
      (c.cpu.mem).read64 (c.cpu.readReg64 .x2 + 8#64) = BitVec.ofNat 64 c.pad.toNat :=
  ⟨rfl, c.padBit⟩

example {base} (c : BlocksInvocation base) (out : Crypto.ARM64.CallFrame.State) (r : blocksSpecification.result c out) :
    nativeAccumulator c out.cpu % (2 ^ 130 - 5) =
      absorb (packWords (limb c.cpu 3) (limb c.cpu 4)) (nativeAccumulator c c.cpu)
        (paddedBlocks (messageAt (c.cpu.mem) (c.cpu.readReg64 .x1) (blocksInputCount c.cpu)) c.pad) % (2 ^ 130 - 5) :=
  r.1.reference

example {base} (c : BlocksInvocation base) (out : Crypto.ARM64.CallFrame.State)
    (result : blocksSpecification.result c out) (empty : blocksInputCount c.cpu = 0) :
    nativeAccumulator c out.cpu = nativeAccumulator c c.cpu :=
  result.1.zeroAccumulator empty

end ARM64

namespace X86_64

example : Stateless.Equal poly1305_blocks.requirements := poly1305_blocks.equal

example {base} (c : BlocksInvocation base) :
    (blocksStateRegion c.cpu).base = c.cpu.regs.get .rdi ∧
    (blocksStateRegion c.cpu).bytes = 64 ∧
    (blocksDataRegion c.cpu).base = c.cpu.regs.get .rsi ∧
    (blocksDataRegion c.cpu).bytes = inputCount c.cpu ∧
    (blocksControlRegion c.cpu).base = c.cpu.regs.get .rdx ∧
    (blocksControlRegion c.cpu).bytes = 16 ∧
    (blocksStackRegion c.cpu).bytes = 72 ∧
    inputCount c.cpu ≤ c.dataCapacity ∧
    blocksSpecification.stepBound c = 160 * inputCount c.cpu + 30 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.dataFits, rfl⟩

open X86

example {base} (c : BlocksInvocation base) (out : Cpu) (r : blocksSpecification.result c out) :
    out.regs.get .rax = 0#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    out.xmm = c.cpu.xmm ∧ out.mmx = c.cpu.mmx ∧ out.mxcsr = c.cpu.mxcsr ∧
    out.fsBase = c.cpu.fsBase ∧ out.gsBase = c.cpu.gsBase ∧
    nativeAccumulator c out < 4 * (2 ^ 64) ^ 2 + 2 ^ 64 ∧
    (∀ p, (blocksScope base c.cpu).protected p → ¬(blocksStackRegion c.cpu).Contains p →
      ¬(blocksAccumulatorRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) :=
  ⟨r.status, r.returns, r.stack, r.saved, r.extra.xmm, r.extra.mmx,
    r.extra.mxcsr, r.extra.fs, r.extra.gs, r.reduced, r.unchanged⟩

example {base} (c : BlocksInvocation base) :
    inputCount c.cpu = (c.cpu.mem.readSize .q (c.cpu.regs.get .rdx)).toNat ∧
      c.cpu.mem.readSize .q (c.cpu.regs.get .rdx + 8#64) = BitVec.ofNat 64 c.pad.toNat :=
  ⟨rfl, c.padBit⟩

example {base} (c : BlocksInvocation base) (out : Cpu) (r : blocksSpecification.result c out) :
    nativeAccumulator c out % (2 ^ 130 - 5) =
      absorb (packWords (limb c.cpu 3) (limb c.cpu 4)) (nativeAccumulator c c.cpu)
        (paddedBlocks (messageAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi) (inputCount c.cpu)) c.pad) % (2 ^ 130 - 5) :=
  r.reference

example {base} (c : BlocksInvocation base) (out : Cpu)
    (result : blocksSpecification.result c out) (empty : inputCount c.cpu = 0) :
    nativeAccumulator c out = nativeAccumulator c c.cpu :=
  result.zeroAccumulator empty

end X86_64

namespace RISCV64

example : Stateless.Equal poly1305_blocks.requirements := poly1305_blocks.equal

example {base} (c : BlocksInvocation base) :
    (blocksStateRegion c.cpu).base = c.cpu.reg 10#5 ∧
    (blocksStateRegion c.cpu).bytes = 64 ∧
    (blocksDataRegion c.cpu).base = c.cpu.reg 11#5 ∧
    (blocksDataRegion c.cpu).bytes = blocksInputCount c.cpu ∧
    (blocksControlRegion c.cpu).base = c.cpu.reg 12#5 ∧
    (blocksControlRegion c.cpu).bytes = 16 ∧
    (blocksStackRegion c.cpu).bytes = 32 ∧
    blocksInputCount c.cpu ≤ c.dataCapacity ∧
    poly1305_blocks.sailTransfer.specification.stepBound c = 160 * blocksInputCount c.cpu + 17 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.dataFits, rfl⟩

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree polyInstruction)
open poly1305_blocks (SailEnvironment sailTransfer)

example {base} (c : BlocksInvocation base) (out : CPU × Machine)
    (r : sailTransfer.specification.result c out) :
    out.1.reg 10#5 = 0#64 ∧ out.1.pc = c.cpu.reg 1#5 ∧
    out.1.reg 2#5 = c.cpu.reg 2#5 ∧ out.1.reg 3#5 = c.cpu.reg 3#5 ∧
    out.1.reg 4#5 = c.cpu.reg 4#5 ∧ nativeAccumulator c out.1 < 4 * (2 ^ 64) ^ 2 + 2 ^ 64 ∧
    (∀ p, (blocksScope base c.cpu).protected p → ¬(blocksStackRegion c.cpu).Contains p →
      ¬(blocksAccumulatorRegion c.cpu).Contains p → out.1.mem.cells p = c.cpu.mem.cells p) :=
  ⟨r.status, r.returns, r.stack, r.abi _ (by decide), r.abi _ (by decide), r.reduced, r.unchanged⟩

example {base} (c : BlocksInvocation base) (env : SailEnvironment c) events (out : CPU × Machine)
    (run : sailTransfer.specification.scheduled c env events out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      c.cpu events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 :=
  run.2

example {base} (c : BlocksInvocation base) :
    blocksInputCount c.cpu = ((c.cpu.mem).read64 (c.cpu.reg 12#5)).toNat ∧
      (c.cpu.mem).read64 (c.cpu.reg 12#5 + 8#64) = BitVec.ofNat 64 c.pad.toNat :=
  ⟨rfl, c.padBit⟩

example {base} (c : BlocksInvocation base) (out : CPU × Machine) (r : sailTransfer.specification.result c out) :
    nativeAccumulator c out.1 % (2 ^ 130 - 5) =
      absorb (packWords (limb c.cpu 3) (limb c.cpu 4)) (nativeAccumulator c c.cpu)
        (paddedBlocks (messageAt (c.cpu.mem) (c.cpu.reg 11#5) (blocksInputCount c.cpu)) c.pad) % (2 ^ 130 - 5) :=
  r.reference

example {base} (c : BlocksInvocation base) (out : CPU × Machine)
    (result : sailTransfer.specification.result c out) (empty : blocksInputCount c.cpu = 0) :
    nativeAccumulator c out.1 = nativeAccumulator c c.cpu :=
  result.zeroAccumulator empty

end RISCV64

end Crypto.Poly1305
