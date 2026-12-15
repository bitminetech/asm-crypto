import Proofs.Secp256k1ECDH

namespace Crypto.Secp256k1.ECDH

open Crypto.Baseline
open Crypto.Kzg.FrFromDigest (digestAt)
open EthLib.Cryptography.Secp256k1 (Fn Point)
open EthLib.Base.ByteOrder (ofBE toBE)

private def agreement (v : Vector UInt8 33) (k : Nat) : Outcome :=
  match (Point.decode ⟨v.toArray⟩).toOption with
  | none => .invalidPeer
  | some q =>
    if h : 0 < k ∧ k < Fn.modulus then
      match Point.mul ⟨k, h.2⟩ q with
      | .infinity => .invalidPeer
      | .affine x y => .shared ((#v[UInt8.ofNat (2 + y.val % 2)] : Vector UInt8 1) ++ toBE 32 x.val)
    else .invalidScalar

example (v : Vector UInt8 33) (d : Vector UInt8 32) :
    reference v d = agreement v (ofBE d.toList) := rfl

private theorem agreement_eq (v : Vector UInt8 33) (k : Nat) :
    agreement v k = derive v k := rfl

attribute [local irreducible] derive

private def code : Outcome → BitVec 64
  | .invalidPeer => 5#64
  | .invalidScalar => 4#64
  | .shared _ => 0#64

private def matchesOutput (outcome : Outcome) (read : Fin 33 → BitVec 8) (unchanged : Prop) : Prop :=
  match outcome with
  | .shared bytes => ∀ i, read i = (bytes.get i).toBitVec
  | _ => unchanged

namespace ARM64

example : Stateless.Equal secp256k1_ecdh.requirements := secp256k1_ecdh.equal

example {base} (c : Call base) :
    (peerInput c.cpu).bytes = 33 ∧ (input c.cpu).bytes = 32 ∧ (output c.cpu).bytes = 33 ∧
    (frame c.cpu).base = c.cpu.sp - 1312#64 ∧ (frame c.cpu).bytes = 1312 ∧
    specification.stepBound c = LiftX.ARM64.stepBound + 4581600 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Call base) (out : Arm64.State) (r : specification.result c out) :
    out.readReg64 .x0 = code (agreement (LiftX.bytesAt c.cpu.mem (c.cpu.readReg64 .x0))
        (ofBE (digestAt c.cpu.mem (c.cpu.readReg64 .x1)).toList)) ∧
    matchesOutput (agreement (LiftX.bytesAt c.cpu.mem (c.cpu.readReg64 .x0))
        (ofBE (digestAt c.cpu.mem (c.cpu.readReg64 .x1)).toList))
      (fun i => out.mem.read8 (c.cpu.readReg64 .x2 + BitVec.ofNat 64 i.val))
      (∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.sp = c.cpu.sp ∧ out.pc = c.cpu.readReg64 .lr ∧
    Crypto.ARM64.Imported.ModeledCPUABI c.cpu out := by
  rw [agreement_eq]
  exact ⟨r.status, r.output, r.stack, r.returns, r.abi⟩

example {base} (c : Call base) (env : c.Environment) (trace out)
    (run : specification.scheduled c env trace out) :
    ∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ trace ⟨out, fpcr⟩ := scheduledFPCR run

end ARM64

namespace X86_64

example : Stateless.Equal secp256k1_ecdh.requirements := secp256k1_ecdh.equal

example {base} (c : Call base) :
    (peerInput c.cpu).bytes = 33 ∧ (input c.cpu).bytes = 32 ∧ (output c.cpu).bytes = 33 ∧
    (frame c.cpu).base = c.cpu.regs.get .rsp - 1264#64 ∧ (frame c.cpu).bytes = 1264 ∧
    specification.stepBound c = nativeBound := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : Call base) (out : X86.Cpu) (r : specification.result c out) :
    out.regs.get .rax = code (agreement (LiftX.bytesAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi))
        (ofBE (digestAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi)).toList)) ∧
    matchesOutput (agreement (LiftX.bytesAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi))
        (ofBE (digestAt (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rsi)).toList))
      (fun i => out.mem.read (c.cpu.regs.get .rdx + BitVec.ofNat 64 i.val))
      (∀ p, (output c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧ out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) := by
  rw [agreement_eq]
  exact ⟨r.status, r.output, r.stack, r.returns, r.platform, r.saved⟩

end X86_64

namespace RISCV64

example : Stateless.Equal secp256k1_ecdh.requirements := secp256k1_ecdh.equal

example {base} (c : SailCall base) :
    (peerInput c.cpu).bytes = 33 ∧ (input c.cpu).bytes = 32 ∧ (output c.cpu).bytes = 33 ∧
    (frame c.cpu).base = c.cpu.reg 2#5 - 1392#64 ∧ (frame c.cpu).bytes = 1392 ∧
    specification.stepBound c = acceptedBound := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : SailCall base) (out : Crypto.RISCV64.CPU) (r : specification.result c out) :
    out.reg 10#5 = code (agreement (LiftX.bytesAt c.cpu.mem (c.cpu.reg 10#5))
        (ofBE (digestAt c.cpu.mem (c.cpu.reg 11#5)).toList)) ∧
    matchesOutput (agreement (LiftX.bytesAt c.cpu.mem (c.cpu.reg 10#5))
        (ofBE (digestAt c.cpu.mem (c.cpu.reg 11#5)).toList))
      (fun i => out.mem.read8 (c.cpu.reg 12#5 + BitVec.ofNat 64 i.val))
      (∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) ∧
    out.reg 2#5 = c.cpu.reg 2#5 ∧ out.pc = c.cpu.reg 1#5 ∧
    out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) := by
  rw [agreement_eq]
  exact ⟨r.status, r.output, r.stack, r.pc, r.gp, r.tp, r.saved⟩

open Crypto.RISCV64.SailPort

example {base} (c : SailCall base) (env : ContractEnvironment c) (trace out)
    (run : specification.scheduled c env trace out) :
    ∃ final, OpSchedule Crypto.X25519.Invert.RISCV64.instruction Crypto.X25519.Invert.RISCV64.Op.width
      Crypto.X25519.Invert.RISCV64.Op.step Crypto.X25519.Invert.RISCV64.Op.accesses
      env.schedule 0 env.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final := run

end RISCV64

end Crypto.Secp256k1.ECDH
