import Proofs.BlsG1AddSelectEqual

set_option autoImplicit false
set_option maxHeartbeats 6000000

open Crypto.BlsG1AddSelect Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode readPoint)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (G1 Fp)

example (l : Layout) :
    l.workspace = ⟨l.work,720⟩ ∧ l.infinity = ⟨l.work,144⟩ ∧
    l.workHead = ⟨l.work,432⟩ ∧ l.workEnd = ⟨l.work+576#64,144⟩ :=
  ⟨rfl,rfl,by simp [Layout.workHead,Layout.workspace,Crypto.BlsFp12Conjugate.slice],rfl⟩

example (p q : Crypto.BlsG1Neg.Point) :
    reference p q = (coordinates (G1.add (decode p) (decode q)),coordinates (G1.zero : G1 Fp)) := rfl

namespace ExpectedARM

open Crypto.BlsG1AddSelect.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.BlsG1Add.Standard.ARM64 (Image imageRegion onePool selectorBase)

example (s : State) :
    layout s = ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2+576#64,s.readReg64 .x2⟩ := rfl

example (base : Word) (s : State) (p : Word) :
    (callerScope base s).exclusive p ↔
      (pointRegion (layout s).out).Contains p ∨ (layout s).infinity.Contains p := Iff.rfl

-- These local premises suffice on the original caller state.
example (base : Word)
    (cpu : State)
    (pc : cpu.pc = selectorBase base)
    (live : cpu.status = .Running)
    (code : (Image.selector.program base).CodeLoaded cpu.mem)
    (resources : Resources (layout cpu))
    (codeValid : (imageRegion base .selector).Valid)
    (poolValid : (onePool base).Valid)
    (poolApart : (layout cpu).workspace.Disjoint (onePool base))
    (outPool : (pointRegion (layout cpu).out).Disjoint (onePool base))
    (workCode : (layout cpu).workspace.Disjoint (imageRegion base .selector))
    (outCode : (pointRegion (layout cpu).out).Disjoint (imageRegion base .selector))
    (aligned : cpu.spAligned = true)
    (returnAlignment : (cpu.readReg64 .lr).toNat % 4 = 0)
    (inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0)
    (outAlignment : (layout cpu).out.toNat % 8 = 0)
    (workAlignment : (layout cpu).work.toNat % 8 = 0)
    (readInput : ∀ side p, (pointRegion ((layout cpu).input side)).Contains p → cpu.mem.canRead p 1 = true)
    (readHead : ∀ p, (layout cpu).workHead.Contains p → cpu.mem.canRead p 1 = true)
    (readEnd : ∀ p, (layout cpu).workEnd.Contains p → cpu.mem.canRead p 1 = true)
    (readPool : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true)
    (writeInfinity : ∀ p, (layout cpu).infinity.Contains p → cpu.mem.canWrite p 1 = true)
    (writeOut : ∀ p, (pointRegion (layout cpu).out).Contains p → cpu.mem.canWrite p 1 = true)
    (one : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus)
    (workspace : Workspace (layout cpu) cpu.mem) : specification.Call base := by
  exact {
    cpu := cpu
    pc := pc
    live := live
    code := code
    resources := resources
    codeValid := codeValid
    poolValid := poolValid
    poolApart := poolApart
    outPool := outPool
    workCode := workCode
    outCode := outCode
    aligned := aligned
    returnAlignment := returnAlignment
    inputAlignment := inputAlignment
    outAlignment := outAlignment
    workAlignment := workAlignment
    readInput := readInput
    readHead := readHead
    readEnd := readEnd
    readPool := readPool
    writeInfinity := writeInfinity
    writeOut := writeOut
    one := one
    workspace := workspace
  }

example {base : Word} (c : Call base) (out : State)
    (h : specification.result c out) :
    pointValue (out.mem) (layout c.cpu).out =
      coordinates (G1.add (decode (readPoint (c.cpu.mem) (layout c.cpu).first))
        (decode (readPoint (c.cpu.mem) (layout c.cpu).second))) ∧
    pointValue (out.mem) (layout c.cpu).work = coordinates (G1.zero : G1 Fp) ∧
    out.readReg64 .x0 = 0#64 ∧
    out.pc = c.cpu.readReg64 .lr ∧
    out.sp = c.cpu.sp ∧
    (∀ p, (callerScope base c.cpu).protected p → ¬(callerScope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.value,h.infinity,h.status,h.ret,h.sp,h.frame⟩

example {base : Word} (c : Call base) (env : c.Environment)
    (events : List (InstructionObservation)) (out : State) (h : specification.scheduled c env events out) :
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
    (∀ e ∈ events, CallAccess (accessScope base c.cpu) (observedAccessEvent e)) ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base) c.cpu events serialOut ∧
      ∀ p, ¬(callerScope base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p := h

example : Stateless.Equal Crypto.BlsG1AddSelect.ARM64.bls_g1_add_select.requirements :=
  Crypto.BlsG1AddSelect.ARM64.bls_g1_add_select.equal

end ExpectedARM

namespace ExpectedRISCV

open Crypto.BlsG1AddSelect.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun Replay)
open Crypto.BlsG1Add (riscvSelectInstructions)
open Crypto.BlsG1Add.Standard.RISCV64 (ReadWindow WriteWindow)

example (s : CPU) :
    layout s = ⟨s.reg 10,s.reg 11,s.reg 12+576#64,s.reg 12⟩ := rfl

example (base : Addr) (s : CPU) (p : Addr) :
    (callerScope base s).exclusive p ↔
      (pointRegion (layout s).out).Contains p ∨ (layout s).infinity.Contains p := Iff.rfl

-- These local premises suffice on the original caller state.
example (base : Addr)
    (cpu : CPU)
    (pc : cpu.pc = base)
    (placement : Placement base cpu)
    (codeValid : (code base).Valid)
    (poolValid : (pool base).Valid)
    (resources : Resources (layout cpu))
    (workPool : (layout cpu).workspace.Disjoint (pool base))
    (outPool : (pointRegion (layout cpu).out).Disjoint (pool base))
    (workCode : (layout cpu).workspace.Disjoint (code base))
    (outCode : (pointRegion (layout cpu).out).Disjoint (code base))
    (stackAlignment : (cpu.reg 2).toNat % 16 = 0)
    (returnAlignment : (cpu.reg 1).toNat % 2 = 0)
    (inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0)
    (outAlignment : (layout cpu).out.toNat % 8 = 0)
    (workAlignment : (layout cpu).work.toNat % 8 = 0)
    (readInput : ∀ side, ReadWindow (pointRegion ((layout cpu).input side)) cpu.mem)
    (readHead : ReadWindow (layout cpu).workHead cpu.mem)
    (readEnd : ReadWindow (layout cpu).workEnd cpu.mem)
    (readPool : ReadWindow (pool base) cpu.mem)
    (writeInfinity : WriteWindow (layout cpu).infinity cpu.mem)
    (writeOut : WriteWindow (pointRegion (layout cpu).out) cpu.mem)
    (one : (readWords cpu.mem (pool base).base).value = 2^384 % modulus)
    (workspace : Workspace (layout cpu) cpu.mem) : specification.Call base := by
  exact {
    cpu := cpu
    pc := pc
    placement := placement
    codeValid := codeValid
    poolValid := poolValid
    resources := resources
    workPool := workPool
    outPool := outPool
    workCode := workCode
    outCode := outCode
    stackAlignment := stackAlignment
    returnAlignment := returnAlignment
    inputAlignment := inputAlignment
    outAlignment := outAlignment
    workAlignment := workAlignment
    readInput := readInput
    readHead := readHead
    readEnd := readEnd
    readPool := readPool
    writeInfinity := writeInfinity
    writeOut := writeOut
    one := one
    workspace := workspace
  }

example {base : Addr} (c : Call base) (out : CPU)
    (h : specification.result c out) :
    pointValue (out.mem) (layout c.cpu).out =
      coordinates (G1.add (decode (readPoint (c.cpu.mem) (layout c.cpu).first))
        (decode (readPoint (c.cpu.mem) (layout c.cpu).second))) ∧
    pointValue (out.mem) (layout c.cpu).work = coordinates (G1.zero : G1 Fp) ∧
    out.reg 10#5 = 0#64 ∧
    out.pc = c.cpu.reg 1 ∧
    out.reg 2 = c.cpu.reg 2 ∧
    (∀ p, (callerScope base c.cpu).protected p → ¬(callerScope base c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) :=
  ⟨h.value,h.infinity,h.status,h.ret,h.saved _ (by simp [protectedInt,protectedRegs]),h.frame⟩

example {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) (h : specification.scheduled c env events out) :
    (∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧
    (∀ e ∈ events, ∀ a ∈ e, CallAccess (accessScope base c.cpu) (memoryEvent a)) ∧
    ∃ serialOut, Replay riscvSelectInstructions base c.cpu events serialOut ∧
      ∀ p, ¬(callerScope base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p := h

example : Stateless.Equal Crypto.BlsG1AddSelect.RISCV64.bls_g1_add_select.requirements :=
  Crypto.BlsG1AddSelect.RISCV64.bls_g1_add_select.equal

end ExpectedRISCV

namespace ExpectedX86

open Crypto.BlsG1AddSelect.X86_64
open X86
open Crypto.X86_64 (Event ReportedAccess byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add (x86SelectInstructions)
open Crypto.BlsG1Add.Standard.X86_64 (CanRead CanWrite)

example (s : Cpu) :
    layout s = ⟨s.regs.get .rdi,s.regs.get .rsi,s.regs.get .rdx+576#64,s.regs.get .rdx⟩ := rfl

example (base : Val) (s : Cpu) (p : Val) :
    (callerScope base s).exclusive p ↔
      (pointRegion (layout s).out).Contains p ∨ (layout s).infinity.Contains p ∨ (stack s).Contains p := Iff.rfl

example (s : Cpu) :
    stack s = ⟨s.regs.get .rsp-56#64,56⟩ ∧ link s = ⟨s.regs.get .rsp,8⟩ := ⟨rfl,rfl⟩

-- These local premises suffice on the original caller state.
example (base : Val)
    (cpu : Cpu)
    (authority : Authority)
    (pc : cpu.rip = base)
    (live : cpu.ms = none)
    (image : loaded x86SelectInstructions base cpu)
    (codeExecutable : ∀ j < byteLength x86SelectInstructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j))
    (resources : Resources (layout cpu))
    (codeValid : (code base).Valid)
    (poolValid : (pool base).Valid)
    (stackValid : (stack cpu).Valid)
    (linkValid : (link cpu).Valid)
    (stackInput : ∀ side, (stack cpu).Disjoint (pointRegion ((layout cpu).input side)))
    (stackOut : (stack cpu).Disjoint (pointRegion (layout cpu).out))
    (stackPool : (stack cpu).Disjoint (pool base))
    (stackCode : (stack cpu).Disjoint (code base))
    (stackWork : (stack cpu).Disjoint (layout cpu).workspace)
    (stackLink : (stack cpu).Disjoint (link cpu))
    (workPool : (layout cpu).workspace.Disjoint (pool base))
    (workCode : (layout cpu).workspace.Disjoint (code base))
    (workLink : (layout cpu).workspace.Disjoint (link cpu))
    (outPool : (pointRegion (layout cpu).out).Disjoint (pool base))
    (outCode : (pointRegion (layout cpu).out).Disjoint (code base))
    (outLink : (pointRegion (layout cpu).out).Disjoint (link cpu))
    (inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0)
    (outAlignment : (layout cpu).out.toNat % 8 = 0)
    (workAlignment : (layout cpu).work.toNat % 8 = 0)
    (stackAlignment : (cpu.regs.get .rsp).toNat % 16 = 8)
    (returnCanonical : canonical (cpu.mem.readSize .q (link cpu).base) = true)
    (readInput : ∀ side, CanRead (pointRegion ((layout cpu).input side)) authority)
    (readHead : CanRead (layout cpu).workHead authority)
    (readEnd : CanRead (layout cpu).workEnd authority)
    (readPool : CanRead (pool base) authority)
    (readLink : CanRead (link cpu) authority)
    (readStack : CanRead (stack cpu) authority)
    (writeStack : CanWrite (stack cpu) authority)
    (writeInfinity : CanWrite (layout cpu).infinity authority)
    (writeOut : CanWrite (pointRegion (layout cpu).out) authority)
    (one : (readWords (byteView cpu.mem) (pool base).base).value = 2^384 % modulus)
    (inputLink : ∀ side, (pointRegion ((layout cpu).input side)).Disjoint (link cpu))
    (workspace : Workspace (layout cpu) (byteView cpu.mem)) : specification.Call base := by
  exact {
    cpu := cpu
    authority := authority
    pc := pc
    live := live
    image := image
    codeExecutable := codeExecutable
    resources := resources
    codeValid := codeValid
    poolValid := poolValid
    stackValid := stackValid
    linkValid := linkValid
    stackInput := stackInput
    stackOut := stackOut
    stackPool := stackPool
    stackCode := stackCode
    stackWork := stackWork
    stackLink := stackLink
    workPool := workPool
    workCode := workCode
    workLink := workLink
    outPool := outPool
    outCode := outCode
    outLink := outLink
    inputAlignment := inputAlignment
    outAlignment := outAlignment
    workAlignment := workAlignment
    stackAlignment := stackAlignment
    returnCanonical := returnCanonical
    readInput := readInput
    readHead := readHead
    readEnd := readEnd
    readPool := readPool
    readLink := readLink
    readStack := readStack
    writeStack := writeStack
    writeInfinity := writeInfinity
    writeOut := writeOut
    one := one
    inputLink := inputLink
    workspace := workspace
  }

example {base : Val} (c : Call base) (out : Cpu)
    (h : specification.result c out) :
    pointValue (byteView out.mem) (layout c.cpu).out =
      coordinates (G1.add (decode (readPoint (byteView c.cpu.mem) (layout c.cpu).first))
        (decode (readPoint (byteView c.cpu.mem) (layout c.cpu).second))) ∧
    pointValue (byteView out.mem) (layout c.cpu).work = coordinates (G1.zero : G1 Fp) ∧
    out.regs.get .rax = 0#64 ∧
    out.rip = c.cpu.mem.readSize .q (link c.cpu).base ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp+8#64 ∧
    (∀ p, (callerScope base c.cpu).protected p → ¬(callerScope base c.cpu).exclusive p →
      out.mem.read p = c.cpu.mem.read p) :=
  ⟨h.value,h.infinity,h.status,h.pc,h.stack,h.frame⟩

example {base : Val} (c : Call base) (env : c.Environment)
    (events : List (Event)) (out : Cpu) (h : specification.scheduled c env events out) :
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    (∀ e ∈ events, CallAccess (accessScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
    ∃ serialOut, LinkedReplay (family base) c.authority c.cpu events serialOut ∧
      ∀ p, ¬(callerScope base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p := h

example : Stateless.Equal Crypto.BlsG1AddSelect.X86_64.bls_g1_add_select.requirements :=
  Crypto.BlsG1AddSelect.X86_64.bls_g1_add_select.equal

end ExpectedX86
