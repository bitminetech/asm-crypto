import Proofs.SHA512Blocks.AllEqual

open Crypto.Baseline
open Crypto.Reference.SHA512Blocks (readState writeState ethLibBlocks toEthLib fromEthLib)
open EthLib.Cryptography.Hash

example (s : Crypto.Reference.SHA512Block.State) (bytes : ByteArray) (start n : Nat)
    (span : start * 128 + 128 * n ≤ bytes.size) :
    Sha512.chain bytes n (128 * start) (by rwa [Nat.mul_comm 128 start]) (toEthLib s) =
      toEthLib (Crypto.Reference.SHA512Blocks.compressBlocks s
        ((List.range' start n).map fun i => Crypto.Reference.SHA512Digest.blockAt bytes.data (128 * i))) :=
  Crypto.Reference.SHA512Blocks.chain_agrees bytes n start (by rwa [Nat.mul_comm 128 start]) s

example (s : Crypto.Reference.SHA512Block.State) (n : Nat) (blocks : Vector UInt8 (128 * n)) :
    ethLibBlocks s n blocks = fromEthLib (Sha512.chain ⟨blocks.toArray⟩ n 0
      (by change 0 + 128 * n ≤ blocks.toArray.size; simp) (toEthLib s)) := rfl

namespace Crypto.SHA512Blocks.ARM64

open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation)
open Crypto.Poly1305.ARM64 (ScheduledExecution)
open Crypto.KzgFrNeg.ARM64 (FramedExecution modelStep modelEnvironment)
open Crypto.SHA512Block.ARM64 (blockProgram hashAddress)
open Crypto.AES128CTR.ARM64 (nativeSaved)

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512Blocks.ARM64.sha512_blocks.requirements :=
  Crypto.SHA512Blocks.ARM64.sha512_blocks.equal

example {base} (c : Invocation base) (env : BorrowEnvironment (specification.scope c) (fun _ => True))
    (events : List InstructionObservation) (out : Arm64.State)
    (ran : specification.scheduled c env events out) (fpcr : BitVec 32) :
    ScheduledExecution (blockProgram base) env 0 c.view events out ∧
      FramedExecution (blockProgram base) env modelStep (modelEnvironment env) 0
        ⟨c.view, fpcr⟩ events ⟨out, fpcr⟩ := ⟨ran.1, ran.2 fpcr⟩

example {base} (c : Invocation base) :
    (frame c.view).bytes = 640 ∧ specification.stepBound c = 16000 * c.args.count.toNat + 6 :=
  ⟨rfl, rfl⟩

example {base} (c : Invocation base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = 0 ∧ out.pc = c.view.readReg64 .lr ∧ out.sp = c.view.sp ∧
    out.status = .Running ∧
    (∀ n : BitVec 5, nativeSaved n.toNat = true → out.readReg64 (.gpr n) = c.view.readReg64 (.gpr n)) ∧
    out.vregs = c.view.vregs ∧ out.fpsr = c.view.fpsr ∧ out.tpidrEl0 = c.view.tpidrEl0 ∧
    (∀ i : Fin 64, out.mem.read8 (hashAddress c.view + BitVec.ofNat 64 i.val) =
      (writeState (ethLibBlocks (readState c.args.state) c.args.count.toNat c.args.data))[i.val].toBitVec) ∧
    (∀ p, (specification.scope c).shared p → out.mem.cells p = c.view.mem.cells p) :=
  ⟨r.status, r.cursor, r.stack, r.running, r.saved, r.vectors, r.fpsr, r.threadPointer, r.chaining, r.shared⟩

example (s : Arm64.State) (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    (returned s 0).mem = s.mem :=
  returned_zero_memory s readable

end Crypto.SHA512Blocks.ARM64

namespace Crypto.SHA512Blocks.X86_64

open X86
open Crypto.X86_64 (Environment Event platformState savedReg)
open Crypto.X86_64.FieldReplay (ScheduledExecution)
open Crypto.SHA512Block.X86_64 (decodeChunk blockImage hashAddress)

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512Blocks.X86_64.sha512_blocks.requirements :=
  Crypto.SHA512Blocks.X86_64.sha512_blocks.equal

example {base} (c : Invocation base) (env : Environment (specification.scope c))
    (events : List Event) (out : Cpu) (ran : specification.scheduled c env events out) :
    ScheduledExecution decodeChunk blockImage base c.authority env 0 c.view events out := ran

example {base} (c : Invocation base) :
    (frame c.view).bytes + (link c.view).bytes = 704 ∧
      specification.stepBound c = 10008 * c.args.count.toNat + 32 := ⟨rfl, rfl⟩

example {base} (c : Invocation base) (out : Cpu) (r : specification.result c out) :
    out.regs.get .rax = 0 ∧ out.regs.get .rsp = c.view.regs.get .rsp + 8 ∧
    out.rip = c.view.mem.readSize .q (c.view.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = c.view.regs.get (savedReg i)) ∧
    platformState out = platformState c.view ∧
    (∀ i : Fin 64, out.mem.read (hashAddress c.view + BitVec.ofNat 64 i.val) =
      (writeState (ethLibBlocks (readState c.args.state) c.args.count.toNat c.args.data))[i.val].toBitVec) ∧
    (∀ p, (specification.scope c).shared p → out.mem.read p = c.view.mem.read p) :=
  ⟨r.status, r.stack, r.cursor, r.live, r.saved, r.platform, r.chaining, r.shared⟩

example (s : Cpu) (ready : CompressorInput s []) (p : Val)
    (away : 696 ≤ (p - Crypto.Poly1305.X86_64.callerStack s 648#64).toNat) :
    (returned 0 s).mem.read p = s.mem.read p :=
  (runCompressor_result s [] ready).outsideAtZero rfl p away

end Crypto.SHA512Blocks.X86_64

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (OpSchedule StateAgrees SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512Blocks.RISCV64.sha512_blocks.requirements :=
  Crypto.SHA512Blocks.RISCV64.sha512_blocks.equal

example {base} (c : Invocation base) (env : c.Env)
    (events : List (List Access)) (out : CPU) (run : specification.scheduled c env events out) :
    ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
      c.machine c.view events next out ∧ StateAgrees next out ∧ SystemRegistersAgree c.machine next := run

example {base} (c : Invocation base) :
    (frame c.view).bytes = 752 ∧ specification.stepBound c = 16400 * c.args.count.toNat + 64 :=
  ⟨rfl, rfl⟩

example {base} (c : Invocation base) (out : CPU) (r : specification.result c out) :
    out.reg 10#5 = 0 ∧ out.pc = c.view.reg 1#5 ∧ out.reg 2#5 = c.view.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.view.reg (frameSlot i.val).register) ∧
    out.reg 3#5 = c.view.reg 3#5 ∧ out.reg 4#5 = c.view.reg 4#5 ∧
    (∀ i : Fin 64, out.mem.read8 (c.view.reg 10#5 + BitVec.ofNat 64 i.val) =
      (writeState (ethLibBlocks (readState c.args.state) c.args.count.toNat c.args.data))[i.val].toBitVec) ∧
    (∀ p, (specification.scope c).shared p → out.mem.cells p = c.view.mem.cells p) :=
  ⟨r.status, r.cursor, r.stack, r.saved, r.platform _ (.inl rfl), r.platform _ (.inr rfl), r.chaining, r.shared⟩

example (s : CPU) (p : Crypto.RISCV64.Addr) (away : outsideFrame s p) :
    (returned s 0).mem.cells p = s.mem.cells p :=
  returned_zero_outside_frame s p away

end Crypto.SHA512Blocks.RISCV64
