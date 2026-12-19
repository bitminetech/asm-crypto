import Proofs.Secp256k1Verify

namespace Crypto.Secp256k1.Verify

open Crypto.Baseline
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.Secp256k1 (Point)
open EthLib.Cryptography.Secp256k1.Ecdsa (verify isLowS)
open EthLib.Base.ByteOrder (ofBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

private def quiet : AccessEvent := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩

private theorem quiet_allowed (b : BorrowScope) : EnvironmentAccess b quiet :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

private def pinned (key : Vector UInt8 33) (hash : Vector UInt8 32)
    (signature : Vector UInt8 64) : Option Bool :=
  match Point.decode ⟨key.toArray⟩ with
  | .error _ => none
  | .ok q =>
    let r := ofBE (signature.toList.take 32)
    let s := ofBE (signature.toList.drop 32)
    some (isLowS s && verify q hash r s)

private theorem pinned_eq (key hash sig) : pinned key hash sig = reference key hash sig := rfl

attribute [local irreducible] pinned reference

example : status none = 5 ∧ status (some true) = 0 ∧ status (some false) = 0 ∧
    Sign.bit64 true = 1 ∧ Sign.bit64 false = 0 := by decide +kernel

namespace ARM64

example {base} (c : Call base) : Nonempty c.Environment :=
  ⟨fun _ s => s,fun _ _ => quiet,fun _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ => quiet_allowed _⟩

example : Stateless.Equal secp256k1_verify.requirements := secp256k1_verify.equal

example {base} (c : Call base) (out : Crypto.ARM64.CallFrame.State)
    (r : specification.result c out) :
    let key := LiftX.bytesAt c.cpu.mem (c.cpu.readReg64 .x0)
    let hash := digestAt c.cpu.mem (c.cpu.readReg64 .x1)
    let sig := digestAt c.cpu.mem (c.cpu.readReg64 .x2) ++ digestAt c.cpu.mem (c.cpu.readReg64 .x2 + 32#64)
    let result := pinned key hash sig
    out.cpu.readReg64 .x0 = status result ∧
    (∀ b, result = some b → out.cpu.mem.read64 (c.cpu.readReg64 .x3) = Sign.bit64 b) ∧
    (status result ≠ 0 → ∀ i : Fin 8,
      out.cpu.mem.cells (c.cpu.readReg64 .x3 + BitVec.ofNat 64 i.val) =
        c.cpu.mem.cells (c.cpu.readReg64 .x3 + BitVec.ofNat 64 i.val)) ∧
    (privateStack c.cpu).bytes = 1856 ∧ out.fpcr = c.fpcr := by
  simp only [pinned_eq]
  exact ⟨r.1.status,r.1.result,r.1.failure,r.1.stackLimit,r.2⟩

example {base} (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, trace ≠ [] ∧ specification.scheduled c left trace u ∧ specification.scheduled d right trace v := by
  obtain ⟨u,v,trace,h,g⟩ := c.paired d left right same
  obtain ⟨_,path,_⟩ := h.1
  exact ⟨u,v,trace,List.ne_nil_of_length_pos path.bounded.1,h,g⟩

end ARM64

namespace X86_64

example {base} (c : Call base) : Nonempty c.Environment :=
  ⟨fun _ s => s.mem,fun _ _ => quiet,fun _ _ => KeepsBorrowed.refl _ _,fun _ _ => quiet_allowed _⟩

example : Stateless.Equal secp256k1_verify.requirements := secp256k1_verify.equal

example {base} (c : Call base) (out : X86.Cpu)
    (r : specification.result c out) :
    let key := LiftX.bytesAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)
    let hash := digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rsi)
    let sig := digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdx) ++ digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdx + 32#64)
    let result := pinned key hash sig
    out.regs.get .rax = status result ∧
    (∀ b, result = some b → (byteView out.mem).read64 (c.cpu.regs.get .rcx) = Sign.bit64 b) ∧
    (status result ≠ 0 → ∀ i : Fin 8,
      (byteView out.mem).cells (c.cpu.regs.get .rcx + BitVec.ofNat 64 i.val) =
        (byteView c.cpu.mem).cells (c.cpu.regs.get .rcx + BitVec.ofNat 64 i.val)) ∧
    (privateStack c.cpu).bytes + (returnSlot c.cpu).bytes = 1816 := by
  simp only [pinned_eq]
  exact ⟨r.status,r.result,r.failure,r.stackLimit⟩

example {base} (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, trace ≠ [] ∧ specification.scheduled c left trace u ∧ specification.scheduled d right trace v := by
  obtain ⟨u,v,trace,h,g⟩ := c.paired d left right same
  obtain ⟨_,path,_⟩ := h.1
  exact ⟨u,v,trace,List.ne_nil_of_length_pos path.bounded.1,h,g⟩

end X86_64

namespace RISCV64

example {base} (c : SailCall base) : Nonempty c.Environment :=
  ⟨⟨fun _ s => s.mem,fun _ _ _ _ => rfl⟩,fun _ _ => quiet,fun _ _ => quiet_allowed _⟩

example : Stateless.Equal secp256k1_verify.requirements := secp256k1_verify.equal

example {base} (c : SailCall base) (out : Crypto.RISCV64.CPU)
    (r : specification.result c out) :
    let key := LiftX.bytesAt c.cpu.mem (c.cpu.reg 10)
    let hash := digestAt c.cpu.mem (c.cpu.reg 11)
    let sig := digestAt c.cpu.mem (c.cpu.reg 12) ++ digestAt c.cpu.mem (c.cpu.reg 12 + 32#64)
    let result := pinned key hash sig
    out.reg 10 = status result ∧
    (∀ b, result = some b → out.mem.read64 (c.cpu.reg 13) = Sign.bit64 b) ∧
    (status result ≠ 0 → ∀ i : Fin 8,
      out.mem.cells (c.cpu.reg 13 + BitVec.ofNat 64 i.val) =
        c.cpu.mem.cells (c.cpu.reg 13 + BitVec.ofNat 64 i.val)) ∧
    (privateStack c.cpu).bytes = 1936 := by
  simp only [pinned_eq]
  exact ⟨r.status,r.result,r.failure,r.stackLimit⟩

example {base} (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, trace ≠ [] ∧ specification.scheduled c left trace u ∧ specification.scheduled d right trace v := by
  obtain ⟨u,v,trace,h,g⟩ := c.paired d left right same
  obtain ⟨_,path,_⟩ := h.1
  exact ⟨u,v,trace,List.ne_nil_of_length_pos path.bounded.1,h,g⟩

open Crypto.RISCV64.SailPort

example {base} (c : SailCall base) (env : c.Environment) (trace out)
    (run : specification.scheduled c env trace out) :
    ∃ final, SailPath base env.schedule 0 c.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final := run.2.1

end RISCV64

end Crypto.Secp256k1.Verify
