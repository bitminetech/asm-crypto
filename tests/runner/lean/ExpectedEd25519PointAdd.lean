import Proofs.Ed25519PointAdd.AllEqual

open Crypto.Baseline Crypto.Ed25519.PointAdd
open Crypto.Ed25519.PointDouble (F fromBytes coefficient)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed coordinate fields)

example (p : PointBytes) (slot : Fin 4) (offset : Fin 32) :
    (coordinate p slot)[offset.val] =
      p[slot.val * 32 + offset.val]'(by have := slot.isLt; have := offset.isLt; omega) :=
  Vector.getElem_ofFn _

example (s : Arm64.State) : ARM64.stackRegion s = ⟨s.sp - 736#64, 736⟩ := rfl
example (s : X86.Cpu) : X86_64.stackRegion s = ⟨s.regs.get .rsp - 712#64, 712⟩ := rfl
example (s : X86.Cpu) : X86_64.returnRegion s = ⟨s.regs.get .rsp, 8⟩ := rfl
example (s : Crypto.RISCV64.CPU) : RISCV64.stackRegion s = ⟨s.reg 2#5 - 752#64, 752⟩ := rfl

example {p q out : PointBytes} (vp : WellFormed p) (vq : WellFormed q)
    (coordinates : (fields out).point = Crypto.Ed25519.PublicKey.add (fields p).point (fields q).point) :
    WellFormed out ∧ (fromBytes out).affine =
      affineAdd (fromBytes p).affine.1 (fromBytes p).affine.2 (fromBytes q).affine.1 (fromBytes q).affine.2 :=
  layout_result vp vq coordinates

example (x y u v : F) : affineAdd x y u v =
    ((x * v + y * u) / (1 + coefficient * x * y * u * v),
      (y * v + x * u) / (1 - coefficient * x * y * u * v)) := rfl

example : Stateless.Equal ARM64.crypto_ed25519_point_add.requirements :=
  ARM64.crypto_ed25519_point_add.equal

example {base} (c : ARM64.specification.Call base) : ARM64.specification.stepBound c = 1695 := rfl

example {base} {c : ARM64.Invocation base} {out} (r : ARM64.Result c out) :
    out.readReg64 .x0 = 0 ∧ WellFormed (ARM64.output c.cpu out) ∧
    (fromBytes (ARM64.output c.cpu out)).affine =
      affineAdd (fromBytes (ARM64.input c.cpu)).affine.1
        (fromBytes (ARM64.input c.cpu)).affine.2
        (fromBytes (ARM64.rightInput c.cpu)).affine.1
        (fromBytes (ARM64.rightInput c.cpu)).affine.2 :=
  ⟨r.serial.status, r.serial.valid, r.serial.affine⟩

example : Stateless.Equal X86_64.crypto_ed25519_point_add.requirements :=
  X86_64.crypto_ed25519_point_add.equal

example {base} (c : X86_64.specification.Call base) : X86_64.specification.stepBound c = 1772 := rfl

example {base} {c : X86_64.Call base} {out} (r : X86_64.Result c out) :
    out.regs.get .rax = 0 ∧ WellFormed (X86_64.output c.cpu out) ∧
    (fromBytes (X86_64.output c.cpu out)).affine =
      affineAdd (fromBytes (X86_64.input c.cpu)).affine.1
        (fromBytes (X86_64.input c.cpu)).affine.2
        (fromBytes (X86_64.rightInput c.cpu)).affine.1
        (fromBytes (X86_64.rightInput c.cpu)).affine.2 :=
  ⟨r.serial.status, r.serial.valid, r.serial.affine⟩

example : Stateless.Equal RISCV64.crypto_ed25519_point_add.requirements :=
  RISCV64.crypto_ed25519_point_add.equal

example {base} (c : RISCV64.specification.Call base) : RISCV64.specification.stepBound c = 2798 := rfl

example {base} {c : RISCV64.Call base} {out} (r : RISCV64.ReferenceResult c out) :
    out.reg 10#5 = 0 ∧ WellFormed (RISCV64.output c.cpu out) ∧
    (fromBytes (RISCV64.output c.cpu out)).affine =
      affineAdd (fromBytes (RISCV64.input c.cpu)).affine.1
        (fromBytes (RISCV64.input c.cpu)).affine.2
        (fromBytes (RISCV64.rightInput c.cpu)).affine.1
        (fromBytes (RISCV64.rightInput c.cpu)).affine.2 :=
  ⟨r.status, r.valid, r.affine⟩

example {base} (c : ARM64.Invocation base)
    (env : Crypto.ARM64.Imported.BorrowEnvironment (ARM64.borrow base c.cpu) (fun _ => True)) (fpcr : BitVec 32) :
    ∃ out obs, ARM64.FramedSchedule base env ARM64.framedStep (ARM64.framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ obs ⟨out, fpcr⟩ ∧ obs.length ≤ 1695 ∧ ARM64.Result c out :=
  ARM64.resultWithFPCR c env fpcr
