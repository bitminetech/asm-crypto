import Proofs.Ed25519PointDecode.AllEqual

open Crypto.Baseline Crypto.Ed25519.PointDecode
open Crypto.RISCV64.SailPort (OpSchedule StateAgrees SystemRegistersAgree)
open EthLib.Base.ByteOrder (ofLE)

example enc : (decodeCalls enc).map (fun p => (ofLE p.1, ofLE p.2.1)) = reference enc :=
  decodeCalls_value enc

example (s : Arm64.State) : ARM64.storageArea s = ⟨s.sp - 704#64, 704⟩ := rfl
example (s : X86.Cpu) : X86_64.storage s = ⟨s.regs.get .rsp - 648#64, 648⟩ := rfl
example (s : Crypto.RISCV64.CPU) : RISCV64.storageArea s = ⟨s.reg 2#5 - 736#64, 736⟩ := rfl

example : Stateless.Equal ARM64.specification.requirements := ARM64.crypto_ed25519_point_decode.equal
example : Stateless.Equal X86_64.specification.requirements := X86_64.crypto_ed25519_point_decode.equal
example : Stateless.Equal RISCV64.specification.requirements := RISCV64.crypto_ed25519_point_decode.equal

example {base} (c : RISCV64.Call base) (env : c.Environment) {events out}
    (run : RISCV64.SailExecution c env events out) :
    ∃ next, OpSchedule Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction
      Crypto.Ed25519.PublicKey.RISCV64.NativeOp.width Crypto.Ed25519.PublicKey.RISCV64.NativeOp.step
      Crypto.Ed25519.PublicKey.RISCV64.NativeOp.accesses env.schedule 0 c.machine c.cpu events next out ∧
      StateAgrees next out ∧ SystemRegistersAgree c.machine next :=
  run

example {base} (c : ARM64.Call base) (env : Crypto.ARM64.Imported.BorrowEnvironment c.scope (fun _ => True))
    {events out} (run : ARM64.Native c env events out) :
    Crypto.ARM64.Linked.LinkedSchedule (ARM64.imageAt base) env 0 c.start.cpu events out.cpu ∧
      out.fpcr = c.start.fpcr :=
  run

example {base} (c : X86_64.Call base) {out} (run : X86_64.Result c out) :
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.entry.cpu :=
  run.1.platform

example {base s} (g : ARM64.CallerGeometry base s) (pc : s.pc = base)
    (live : s.status = .Running) (fpcr : BitVec 32) :
    ∃ final events, ARM64.DecoderReturned base ⟨s, fpcr⟩ final events (decodeCalls (ARM64.rawEncoding s)) ∧
      ARM64.FramedLinked (ARM64.imageAt base) ⟨s, fpcr⟩ events final :=
  g.fpcrFromOriginal pc live fpcr

example {base} (c : ARM64.Call base) {out} (run : ARM64.specification.result c out) :
    out.cpu.vregs = c.start.cpu.vregs ∧ out.cpu.fpsr = c.start.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.start.cpu.tpidrEl0 ∧
    out.cpu.readReg64 .x18 = c.start.cpu.readReg64 .x18 ∧ out.fpcr = c.start.fpcr := by
  have h := run.platform
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2.1) h,
    congrArg (fun p => p.2.2.2) h, run.fpcr⟩

example {base} (c : X86_64.Call base) (env : Crypto.X86_64.Environment (X86_64.Borrowed base c.entry.cpu))
    {events out} (run : X86_64.specification.scheduled c env events out) :
    X86_64.ScheduledPath base c.entry.auth env 0 c.entry.cpu events out :=
  run

example {base} (c : ARM64.Call base) {out} (run : ARM64.specification.result c out)
    {x y z t} (accepted : decodeCalls (ARM64.rawEncoding c.start.cpu) = some (x, y, z, t)) :
    out.cpu.readReg64 .x0 = 0#64 ∧
    Crypto.Ed25519.FePow.ARM64.fieldAt out.cpu (c.start.cpu.readReg64 .x1) = x ∧
    Crypto.Ed25519.FePow.ARM64.fieldAt out.cpu (c.start.cpu.readReg64 .x1 + 32#64) = y ∧
    Crypto.Ed25519.FePow.ARM64.fieldAt out.cpu (c.start.cpu.readReg64 .x1 + 64#64) = z ∧
    Crypto.Ed25519.FePow.ARM64.fieldAt out.cpu (c.start.cpu.readReg64 .x1 + 96#64) = t := by
  exact ⟨by simpa [accepted] using run.status, run.point x y z t accepted⟩

example {base} (c : ARM64.Call base) {out} (run : ARM64.specification.result c out)
    (rejected : decodeCalls (ARM64.rawEncoding c.start.cpu) = none) :
    out.cpu.readReg64 .x0 = 5#64 ∧ ∀ p, (ARM64.callerOutput c.start.cpu).Contains p →
      out.cpu.mem.cells p = c.start.cpu.mem.cells p := by
  refine ⟨by simpa [rejected] using run.status, ?_⟩
  intro p output
  exact run.keeps p (.inr (c.owned.output p output)) (fun stack => c.geometry.outputSeparate p ⟨stack, output⟩)
    (.inl (by simp [rejected]))

example {base} (c : X86_64.Call base) {out} (run : X86_64.specification.result c out)
    {x y z t} (accepted : decodeCalls (X86_64.inputBytes c.entry.cpu) = some (x, y, z, t)) :
    out.regs.get .rax = 0#64 ∧
    Crypto.Ed25519.FePow.X86_64.fieldAt out (c.entry.cpu.regs.get .rsi) = x ∧
    Crypto.Ed25519.FePow.X86_64.fieldAt out (c.entry.cpu.regs.get .rsi + 32#64) = y ∧
    Crypto.Ed25519.FePow.X86_64.fieldAt out (c.entry.cpu.regs.get .rsi + 64#64) = z ∧
    Crypto.Ed25519.FePow.X86_64.fieldAt out (c.entry.cpu.regs.get .rsi + 96#64) = t := by
  exact ⟨by simpa [accepted] using run.1.status, run.1.point x y z t accepted⟩

example {base} (c : X86_64.Call base) {out} (run : X86_64.specification.result c out)
    (rejected : decodeCalls (X86_64.inputBytes c.entry.cpu) = none) :
    out.regs.get .rax = 5#64 ∧ ∀ p, (X86_64.callerOutput c.entry.cpu).Contains p →
      out.mem.read p = c.entry.cpu.mem.read p := by
  refine ⟨by simpa [rejected] using run.1.status, ?_⟩
  intro p output
  exact run.2.1 p (.inr (.inr output)) (fun stack => c.entry.stackOutput p ⟨stack, output⟩)
    (.inl (by simp [rejected]))

example {base} (c : RISCV64.Call base) {out} (run : RISCV64.specification.result c out)
    {x y} (accepted : (decodeCalls (Crypto.Ed25519.FePow.RISCV64.fieldAt c.cpu (c.cpu.reg 10#5))).map
      (fun p => (p.1, p.2.1)) = some (x, y)) :
    RISCV64.SuccessfulPoint c.cpu out (c.cpu.reg 11#5) x y :=
  run.1.point x y accepted

example {base} (c : RISCV64.Call base) {out} (run : RISCV64.specification.result c out)
    (rejected : decodeCalls (Crypto.Ed25519.FePow.RISCV64.fieldAt c.cpu (c.cpu.reg 10#5)) = none) :
    out.reg 10#5 = 5#64 ∧ ∀ p, (RISCV64.callOutput c.cpu).Contains p →
      out.mem.cells p = c.cpu.mem.cells p := by
  refine ⟨by simpa [rejected] using run.1.status, ?_⟩
  intro p output
  exact run.1.frame p (.inr (c.geometry.outputScope p output)) (fun stack => c.geometry.stackOutput p ⟨stack, output⟩)
    (.inl (by simp [rejected]))
