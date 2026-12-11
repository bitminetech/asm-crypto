import Proofs.SHA512Final.AllEqual

open Crypto.Reference.SHA512Final (Input finalize padding seededChain)
open Crypto.Reference.SHA512Blocks (fromEthLib toEthLib)
open Crypto.SHA512OneShot (blockFromBytes)
open Crypto.SHA512Final (paddingWitness)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open EthLib.Cryptography.Hash

example (input : Input) (processed : Array UInt8)
    (size : processed.size = input.count.toNat / 128 * 128) :
    (Sha512.pad ⟨processed ++ input.tail.toArray⟩).data = processed ++ padding input :=
  Crypto.Reference.SHA512Final.upstream_padding input processed size

example (input : Input) :
    seededChain input = Sha512.chain ⟨padding input⟩
      (if input.count.toNat % 128 < 112 then 1 else 2) 0
      (by simp [Sha512.BLOCK_SIZE_BYTES, ByteArray.size, Crypto.Reference.SHA512Final.padding_size,
        Crypto.Reference.SHA512Digest.finalBlockCount]) (toEthLib input.chain) := rfl

example (input : Input) :
    (0, fromEthLib (seededChain input), (Sha512.digest (seededChain input)).data) =
      ((finalize input).1, (finalize input).2.1, (finalize input).2.2.toArray) := by
  rw [Crypto.Reference.SHA512Final.seededDigest_agrees,
    Crypto.Reference.SHA512Final.seededChain_agrees, Crypto.Reference.SHA512Blocks.fromEthLib_toEthLib]
  rfl

namespace Crypto.SHA512Final.X86_64

open X86
open Crypto.X86_64 (Event byteView platformState savedReg)

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512Final.X86_64.sha512_final.requirements :=
  Crypto.SHA512Final.X86_64.sha512_final.equal

example {base : Val} (call : Invocation base) (env : call.env) (events : List Event)
    (out : Cpu) (ran : specification.scheduled call env events out) :
    LinkedSchedule base call.authority env 0 call.cpu events out := ran

example {base : Val} (call : Invocation base) (out : Cpu) (r : Result call out) :
    out.regs.get .rax = 0 ∧ out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = call.cpu.regs.get .rsp + 8 ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)) ∧
    platformState out = platformState call.cpu ∧
    (∀ i : Fin 8, out.mem.readSize .q (address call.cpu i) =
      (fromEthLib (seededChain call.input)).words.get i) ∧
    (∀ i : Fin 64, out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
      ((Sha512.digest (seededChain call.input)).data[i.val]'(by rw [Crypto.Reference.SHA512Final.seededDigest_agrees]; simp)).toBitVec) ∧
    (∀ p, (scope base call.cpu).shared p → out.mem.read p = call.cpu.mem.read p) := by
  refine ⟨r.abi.status, r.abi.returnPC, r.abi.stack, r.abi.live, r.abi.saved, r.abi.platform, ?_, ?_, r.shared⟩
  · intro i
    rw [Crypto.Reference.SHA512Final.seededChain_agrees, Crypto.Reference.SHA512Blocks.fromEthLib_toEthLib]
    exact r.chain i
  · intro i
    simpa only [Crypto.Reference.SHA512Final.seededDigest_agrees, Vector.getElem_toArray] using r.digest i

example {base : Val} (call : Invocation base) :
    (stack call.cpu).bytes + (returnSlot call.cpu).bytes = 768 ∧ specification.stepBound call = 22500 :=
  ⟨rfl, rfl⟩

example {base : Val} (call : Invocation base) (out : Cpu) (r : Result call out) :
    out.mem.readSize .q (call.cpu.regs.get .rdi + 64#64) = call.input.count ∧
    blockFromBytes (byteView out.mem) (call.cpu.regs.get .rdi + 72#64) =
      lastPadBlock (paddingWitness call.input) := ⟨r.count, r.finalBuffer⟩

end Crypto.SHA512Final.X86_64

namespace Crypto.SHA512Final.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512Final.ARM64.sha512_final.requirements :=
  Crypto.SHA512Final.ARM64.sha512_final.equal

example {base} (call : Invocation base) (env : call.env) (events : List InstructionObservation)
    (out : Arm64.State) (ran : specification.scheduled call env events out) (fpcr : BitVec 32) :
    FramedSchedule env 0 ⟨call.actual, fpcr⟩ events ⟨out, fpcr⟩ := ran fpcr

example {base} (call : Invocation base) (out : Arm64.State) (r : Result call out) :
    OrdinaryABI call.actual out ∧
    (∀ i : Fin 8, out.mem.read64 (call.view.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
      (fromEthLib (seededChain call.input)).words.get i) ∧
    (∀ i : Fin 64, out.mem.read8 (call.view.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      ((Sha512.digest (seededChain call.input)).data[i.val]'(by rw [Crypto.Reference.SHA512Final.seededDigest_agrees]; simp)).toBitVec) ∧
    (∀ p, call.owned.shared p → out.mem.cells p = call.actual.mem.cells p) := by
  refine ⟨physicalABI r, ?_, ?_, r.shared⟩
  · intro i
    rw [Crypto.Reference.SHA512Final.seededChain_agrees, Crypto.Reference.SHA512Blocks.fromEthLib_toEthLib]
    exact r.chain i
  · intro i
    simpa only [Crypto.Reference.SHA512Final.seededDigest_agrees, Vector.getElem_toArray] using r.digest i

example {base} (call : Invocation base) :
    (stackRegion call.view).bytes = 736 ∧ specification.stepBound call = 33100 := ⟨rfl, rfl⟩

example {base} (call : Invocation base) (out : Arm64.State) (r : Result call out) :
    out.mem.read64 (call.view.readReg64 .x0 + 64#64) = call.input.count ∧
    blockFromBytes out.mem (call.view.readReg64 .x0 + 72#64) =
      lastPadBlock (paddingWitness call.input) := ⟨r.count, r.finalBuffer⟩

end Crypto.SHA512Final.ARM64

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (OpSchedule StateAgrees SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult)
open Crypto.SHA512Final (paddingWitness)

example : Crypto.Baseline.Stateless.Equal Crypto.SHA512Final.RISCV64.sha512_final.requirements :=
  Crypto.SHA512Final.RISCV64.sha512_final.equal

example {base} (call : Invocation base) (env : call.Env) (events : List (List Access))
    (out : CPU) (ran : specification.scheduled call env events out) :
    ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
      call.machine call.actual events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next := ran

example {base} (call : Invocation base) (out : CPU) (r : Result call out) :
    CallABIResult call.actual out ∧
    (∀ i : Fin 8, out.mem.read64 (hashAddr call.view i) = (fromEthLib (seededChain call.input)).words.get i) ∧
    (∀ i : Fin 64, out.mem.read8 (call.view.reg 11#5 + BitVec.ofNat 64 i.val) =
      ((Sha512.digest (seededChain call.input)).data[i.val]'(by rw [Crypto.Reference.SHA512Final.seededDigest_agrees]; simp)).toBitVec) ∧
    (∀ p, (scope base call.view).shared p → out.mem.cells p = call.actual.mem.cells p) := by
  refine ⟨physicalABI r, ?_, ?_, r.shared⟩
  · intro i
    rw [Crypto.Reference.SHA512Final.seededChain_agrees, Crypto.Reference.SHA512Blocks.fromEthLib_toEthLib]
    exact r.functional.chain i
  · intro i
    simpa only [Crypto.Reference.SHA512Final.seededDigest_agrees, Vector.getElem_toArray] using r.functional.digest i

example {base} (call : Invocation base) :
    (stackRegion call.view).bytes = 864 ∧ specification.stepBound call = 40500 := ⟨rfl, rfl⟩

example {base} (call : Invocation base) (out : CPU) (r : Result call out) :
    out.mem.read64 (call.view.reg 10#5 + 64#64) = call.input.count ∧
    blockFromBytes out.mem (call.view.reg 10#5 + 72#64) =
      lastPadBlock (paddingWitness call.input) := ⟨r.functional.count, r.functional.finalBuffer⟩

end Crypto.SHA512Final.RISCV64
