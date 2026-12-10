import Proofs.BlsG1AddCanonicalEqual

namespace CheckARM
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.ARM64
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.ARM64 (layout)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305 (Word)
example (s : Arm64.State) : (layout s).first = s.readReg64 .x0 := rfl
example (s : Arm64.State) : (layout s).second = s.readReg64 .x1 := rfl
example (s : Arm64.State) : (layout s).destination = s.readReg64 .x2 := rfl
example (p : Crypto.Poly1305.Word) : (pointRegion p).bytes = 144 := rfl
example (p q : Crypto.BlsG1Neg.Point) : reference p q = coordinates (EthLib.Cryptography.Bls.G1.add (decode p) (decode q)) := rfl
example (p : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) (h : p.z = 0) : onCurve p := Or.inl h
example (s : Arm64.State) : (stackRegion s).base = s.sp - 1424#64 := rfl
example (s : Arm64.State) : (stackRegion s).bytes = 1424 := rfl

-- The public entry premises apply to the original caller state.
example (base : Crypto.Poly1305.Word)
    (cpu : Arm64.State)
    (pc : cpu.pc = base)
    (live : cpu.status = .Running)
    (code : ImagesLoaded base cpu)
    (codeValid : ∀ image, (imageRegion base image).Valid)
    (poolValid : ∀ op, (constantPool base op).Valid)
    (oneValid : (onePool base).Valid)
    (stackValid : (stackRegion cpu).Valid)
    (sourceValid : ∀ second, (pointRegion (source (layout cpu) second)).Valid)
    (outputValid : (pointRegion (layout cpu).destination).Valid)
    (disjoint : ∀ second,
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) second)))
    (stackSource : ∀ second, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) second)))
    (stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination))
    (stackPool : ∀ op, (stackRegion cpu).Disjoint (constantPool base op))
    (stackOne : (stackRegion cpu).Disjoint (onePool base))
    (stackCode : ∀ image, (stackRegion cpu).Disjoint (imageRegion base image))
    (outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (constantPool base op))
    (outOne : (pointRegion (layout cpu).destination).Disjoint (onePool base))
    (outCode : ∀ image, (pointRegion (layout cpu).destination).Disjoint (imageRegion base image))
    (readSource : ∀ second p, (pointRegion (source (layout cpu) second)).Contains p → cpu.mem.canRead p 1 = true)
    (readPool : ∀ op p, (constantPool base op).Contains p → cpu.mem.canRead p 1 = true)
    (readOne : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true)
    (readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true)
    (writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true)
    (writeOutput : ∀ p, (pointRegion (layout cpu).destination).Contains p → cpu.mem.canWrite p 1 = true)
    (aligned : cpu.spAligned = true)
    (alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0)
    (alignedSource : ∀ second, (source (layout cpu) second).toNat % 8 = 0)
    (alignedOutput : (layout cpu).destination.toNat % 8 = 0)
    (canonical : ∀ second i, inputValue (layout cpu) cpu.mem second i < modulus)
    (modulusMatches : ∀ op, readWords cpu.mem (constantPool base op).base = modulusWords)
    (oneMatches : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus)
    (inverseMatches : cpu.mem.read64 ((constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (alignedCode : base.toNat % 4 = 0)
    (curveFirst : onCurve (decode (firstPoint cpu)))
    (curveSecond : onCurve (decode (secondPoint cpu))) : Ambient.specification.Call base :=
  ⟨cpu, pc, live, code, codeValid, poolValid, oneValid, stackValid, sourceValid, outputValid, disjoint, stackSource, stackOutput, stackPool, stackOne, stackCode, outPool, outOne, outCode, readSource, readPool, readOne, readStack, writeStack, writeOutput, aligned, alignedReturn, alignedSource, alignedOutput, canonical, modulusMatches, oneMatches, inverseMatches, alignedCode, curveFirst, curveSecond⟩

example {base : Crypto.Poly1305.Word} (c : Ambient.Call base) (out : Arm64.State) (h : Ambient.specification.result c out) :
    pointValue (out.mem) (layout c.cpu).destination =
      coordinates (EthLib.Cryptography.Bls.G1.add (decode (firstPoint c.cpu)) (decode (secondPoint c.cpu))) ∧
    out.readReg64 .x0 = 0#64 := ⟨h.value, h.status⟩

example {base : Crypto.Poly1305.Word} (c : Ambient.Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : Arm64.State)
    (h : Ambient.specification.scheduled c env events out) :
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
    ∃ serialOut, Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base) c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p := h

example : Stateless.Equal Crypto.BlsG1Add.Standard.ARM64.Ambient.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.ARM64.Ambient.bls_g1_add.equal
end CheckARM

namespace CheckRISCV
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.RISCV64
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
example (s : Crypto.RISCV64.CPU) : (layout s).first = s.reg 10#5 := rfl
example (s : Crypto.RISCV64.CPU) : (layout s).second = s.reg 11#5 := rfl
example (s : Crypto.RISCV64.CPU) : (layout s).destination = s.reg 12#5 := rfl
example (p : Crypto.RISCV64.Addr) : (pointRegion p).bytes = 144 := rfl
example (p q : Crypto.BlsG1Neg.Point) : reference p q = coordinates (EthLib.Cryptography.Bls.G1.add (decode p) (decode q)) := rfl
example (p : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) (h : p.z = 0) : onCurve p := Or.inl h
example (s : Crypto.RISCV64.CPU) : (stackRegion s).base = s.reg 2 - 1504#64 := rfl
example (s : Crypto.RISCV64.CPU) : (stackRegion s).bytes = 1504 := rfl

-- The public entry premises apply to the original caller state.
example (base : Crypto.RISCV64.Addr)
    (cpu : CPU)
    (pc : cpu.pc = base)
    (placed : Placed cpu cpu)
    (sourceValid : ∀ second, (pointRegion (source (layout cpu) second)).Valid)
    (outputValid : (pointRegion (layout cpu).destination).Valid)
    (stackValid : (stackRegion cpu).Valid)
    (poolValid : ∀ op, (poolRegion cpu op).Valid)
    (oneValid : (oneRegion cpu).Valid)
    (codeValid : ∀ r, (extent cpu r).Valid)
    (stackSource : ∀ second, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) second)))
    (stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination))
    (stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion cpu op))
    (stackOne : (stackRegion cpu).Disjoint (oneRegion cpu))
    (stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r))
    (outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu op))
    (outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion cpu))
    (outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r))
    (disjoint : ∀ second,
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) second)))
    (readSource : ∀ second, ReadWindow (pointRegion (source (layout cpu) second)) cpu.mem)
    (readStack : ReadWindow (stackRegion cpu) cpu.mem)
    (readPool : ∀ op, ReadWindow (poolRegion cpu op) cpu.mem)
    (readOne : ReadWindow (oneRegion cpu) cpu.mem)
    (writeStack : WriteWindow (stackRegion cpu) cpu.mem)
    (writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem)
    (stackAligned : (cpu.reg 2).toNat % 16 = 0)
    (returnAligned : (cpu.reg 1).toNat % 2 = 0)
    (sourceAligned : ∀ second, (source (layout cpu) second).toNat % 8 = 0)
    (outputAligned : (layout cpu).destination.toNat % 8 = 0)
    (canonical : ∀ side i, inputValue (layout cpu) cpu.mem side i < modulus)
    (oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384 % modulus)
    (modulusMatches : ∀ op, readWords cpu.mem (poolRegion cpu op).base = modulusWords)
    (inverseMatches : cpu.mem.read64 ((poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (curveFirst : onCurve (decode (firstPoint cpu)))
    (curveSecond : onCurve (decode (secondPoint cpu))) : Ambient.specification.Call base :=
  ⟨cpu, pc, placed, sourceValid, outputValid, stackValid, poolValid, oneValid, codeValid, stackSource, stackOutput, stackPool, stackOne, stackCode, outPool, outOne, outCode, disjoint, readSource, readStack, readPool, readOne, writeStack, writeOutput, stackAligned, returnAligned, sourceAligned, outputAligned, canonical, oneMatches, modulusMatches, inverseMatches, curveFirst, curveSecond⟩

example {base : Crypto.RISCV64.Addr} (c : Ambient.Call base) (out : Crypto.RISCV64.CPU) (h : Ambient.specification.result c out) :
    pointValue (out.mem) (layout c.cpu).destination =
      coordinates (EthLib.Cryptography.Bls.G1.add (decode (firstPoint c.cpu)) (decode (secondPoint c.cpu))) ∧
    out.reg 10#5 = 0#64 := ⟨h.value, h.status⟩

example {base : Crypto.RISCV64.Addr} (c : Ambient.Call base) (env : c.Environment)
    (events : List (List Access)) (out : Crypto.RISCV64.CPU)
    (h : Ambient.specification.scheduled c env events out) :
    (∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
      StateAgrees machine out ∧ SystemRegistersAgree env.machine machine) ∧
    ∃ serialOut, Path c.cpu c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p := h

example : Stateless.Equal Crypto.BlsG1Add.Standard.RISCV64.Ambient.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.RISCV64.Ambient.bls_g1_add.equal
end CheckRISCV

namespace CheckX86
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.X86_64
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.X86_64 (layout)
open X86 (Cpu Val canonical)
open Crypto.X86_64 (byteView Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
example (s : X86.Cpu) : (layout s).first = s.regs.get .rdi := rfl
example (s : X86.Cpu) : (layout s).second = s.regs.get .rsi := rfl
example (s : X86.Cpu) : (layout s).destination = s.regs.get .rdx := rfl
example (p : X86.Val) : (pointRegion p).bytes = 144 := rfl
example (p q : Crypto.BlsG1Neg.Point) : reference p q = coordinates (EthLib.Cryptography.Bls.G1.add (decode p) (decode q)) := rfl
example (p : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) (h : p.z = 0) : onCurve p := Or.inl h
example (s : X86.Cpu) : (stackRegion s).base = s.regs.get .rsp - 1384#64 := rfl
example (s : X86.Cpu) : (stackRegion s).bytes + (linkRegion s).bytes = 1392 := rfl

-- The public entry premises apply to the original caller state.
example (base : X86.Val)
    (cpu : Cpu)
    (authority : Authority)
    (pc : cpu.rip = base)
    (live : cpu.ms = none)
    (code : ∀ r : Image, loaded r.bytes (r.address base) cpu)
    (codeExtent : ∀ r, (imageRegion base r).Valid)
    (codeExecutable : ∀ (r : Image) j, j < byteLength r.bytes →
    X86.canonical (r.address base + BitVec.ofNat 64 j) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 j))
    (sourceValid : ∀ second, (pointRegion (source (layout cpu) second)).Valid)
    (outputValid : (pointRegion (layout cpu).destination).Valid)
    (stackValid : (stackRegion cpu).Valid)
    (poolValid : ∀ op, (poolRegion base op).Valid)
    (oneValid : (oneRegion base).Valid)
    (linkValid : (linkRegion cpu).Valid)
    (stackSource : ∀ second, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) second)))
    (stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination))
    (stackLink : (stackRegion cpu).Disjoint (linkRegion cpu))
    (stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion base op))
    (stackOne : (stackRegion cpu).Disjoint (oneRegion base))
    (stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion base r))
    (outLink : (pointRegion (layout cpu).destination).Disjoint (linkRegion cpu))
    (outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion base op))
    (outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion base))
    (outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (imageRegion base r))
    (disjoint : ∀ second,
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) second)))
    (readSource : ∀ second, CanRead (pointRegion (source (layout cpu) second)) authority)
    (readStack : CanRead (stackRegion cpu) authority)
    (readPool : ∀ op, CanRead (poolRegion base op) authority)
    (readOne : CanRead (oneRegion base) authority)
    (readLink : CanRead (linkRegion cpu) authority)
    (writeStack : CanWrite (stackRegion cpu) authority)
    (writeOutput : CanWrite (pointRegion (layout cpu).destination) authority)
    (alignedSource : ∀ second, (source (layout cpu) second).toNat % 8 = 0)
    (alignedOutput : (layout cpu).destination.toNat % 8 = 0)
    (alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8)
    (returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true)
    (calleeCanonical : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages, canonical (callee base stage) = true)
    (resumeCanonical : ∀ offset ∈ StandardImage.x86Calls, canonical (resume base offset) = true)
    (canonicalInput : ∀ second i, inputValue (layout cpu) (byteView cpu.mem) second i < modulus)
    (oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384 % modulus)
    (doubleCanonical : canonical (Image.double.address base) = true)
    (selectorCanonical : canonical (Image.selector.address base) = true)
    (doubleResume : canonical (resume base 792) = true)
    (selectorResume : canonical (resume base 806) = true)
    (modulusMatches : ∀ op, readWords (byteView cpu.mem) (poolRegion base op).base = modulusWords)
    (inverseMatches : cpu.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (curveFirst : onCurve (decode (firstPoint cpu)))
    (curveSecond : onCurve (decode (secondPoint cpu))) : Ambient.specification.Call base :=
  ⟨cpu, authority, pc, live, code, codeExtent, codeExecutable, sourceValid, outputValid, stackValid, poolValid, oneValid, linkValid, stackSource, stackOutput, stackLink, stackPool, stackOne, stackCode, outLink, outPool, outOne, outCode, disjoint, readSource, readStack, readPool, readOne, readLink, writeStack, writeOutput, alignedSource, alignedOutput, alignedStack, returnCanonical, calleeCanonical, resumeCanonical, canonicalInput, oneMatches, doubleCanonical, selectorCanonical, doubleResume, selectorResume, modulusMatches, inverseMatches, curveFirst, curveSecond⟩

example {base : X86.Val} (c : Ambient.Call base) (out : X86.Cpu) (h : Ambient.specification.result c out) :
    pointValue (byteView out.mem) (layout c.cpu).destination =
      coordinates (EthLib.Cryptography.Bls.G1.add (decode (firstPoint c.cpu)) (decode (secondPoint c.cpu))) ∧
    out.regs.get .rax = 0#64 := ⟨h.value, h.status⟩

example {base : X86.Val} (c : Ambient.Call base) (env : c.Environment)
    (events : List Event) (out : X86.Cpu)
    (h : Ambient.specification.scheduled c env events out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    ∃ serialOut, Crypto.X86_64.Linked.LinkedReplay (family base) c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p := h

example : Stateless.Equal Crypto.BlsG1Add.Standard.X86_64.Ambient.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.X86_64.Ambient.bls_g1_add.equal
end CheckX86

namespace CheckADX
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode onCurve)
open Crypto.BlsG1Add.Standard.X86_64.ADX
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.X86_64 (layout)
open X86 (Cpu Val canonical)
open Crypto.X86_64 (byteView Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
example (s : X86.Cpu) : (layout s).first = s.regs.get .rdi := rfl
example (s : X86.Cpu) : (layout s).second = s.regs.get .rsi := rfl
example (s : X86.Cpu) : (layout s).destination = s.regs.get .rdx := rfl
example (p : X86.Val) : (pointRegion p).bytes = 144 := rfl
example (p q : Crypto.BlsG1Neg.Point) : reference p q = coordinates (EthLib.Cryptography.Bls.G1.add (decode p) (decode q)) := rfl
example (p : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) (h : p.z = 0) : onCurve p := Or.inl h
example (s : X86.Cpu) : (stackRegion s).base = s.regs.get .rsp - 1384#64 := rfl
example (s : X86.Cpu) : (stackRegion s).bytes + (linkRegion s).bytes = 1392 := rfl

-- The public entry premises apply to the original caller state.
example (base : X86.Val)
    (cpu : Cpu)
    (authority : Authority)
    (pc : cpu.rip = base)
    (live : cpu.ms = none)
    (code : ∀ r : Image, loaded r.bytes (r.address base) cpu)
    (codeExtent : ∀ r, (imageRegion base r).Valid)
    (codeExecutable : ∀ (r : Image) j, j < byteLength r.bytes →
    X86.canonical (r.address base + BitVec.ofNat 64 j) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 j))
    (sourceValid : ∀ second, (pointRegion (source (layout cpu) second)).Valid)
    (outputValid : (pointRegion (layout cpu).destination).Valid)
    (stackValid : (stackRegion cpu).Valid)
    (poolValid : ∀ op, (poolRegion base op).Valid)
    (oneValid : (oneRegion base).Valid)
    (linkValid : (linkRegion cpu).Valid)
    (stackSource : ∀ second, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) second)))
    (stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination))
    (stackLink : (stackRegion cpu).Disjoint (linkRegion cpu))
    (stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion base op))
    (stackOne : (stackRegion cpu).Disjoint (oneRegion base))
    (stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion base r))
    (outLink : (pointRegion (layout cpu).destination).Disjoint (linkRegion cpu))
    (outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion base op))
    (outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion base))
    (outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (imageRegion base r))
    (disjoint : ∀ second,
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) second)))
    (readSource : ∀ second, CanRead (pointRegion (source (layout cpu) second)) authority)
    (readStack : CanRead (stackRegion cpu) authority)
    (readPool : ∀ op, CanRead (poolRegion base op) authority)
    (readOne : CanRead (oneRegion base) authority)
    (readLink : CanRead (linkRegion cpu) authority)
    (writeStack : CanWrite (stackRegion cpu) authority)
    (writeOutput : CanWrite (pointRegion (layout cpu).destination) authority)
    (alignedSource : ∀ second, (source (layout cpu) second).toNat % 8 = 0)
    (alignedOutput : (layout cpu).destination.toNat % 8 = 0)
    (alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8)
    (returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true)
    (calleeCanonical : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages, canonical (callee base stage) = true)
    (resumeCanonical : ∀ offset ∈ StandardImage.x86ADXCalls, canonical (resume base offset) = true)
    (canonicalInput : ∀ second i, inputValue (layout cpu) (byteView cpu.mem) second i < modulus)
    (oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384 % modulus)
    (doubleCanonical : canonical (Image.double.address base) = true)
    (selectorCanonical : canonical (Image.selector.address base) = true)
    (doubleResume : canonical (resume base 792) = true)
    (selectorResume : canonical (resume base 806) = true)
    (modulusMatches : ∀ op, readWords (byteView cpu.mem) (poolRegion base op).base = modulusWords)
    (inverseMatches : cpu.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (curveFirst : onCurve (decode (firstPoint cpu)))
    (curveSecond : onCurve (decode (secondPoint cpu))) : Ambient.specification.Call base :=
  ⟨cpu, authority, pc, live, code, codeExtent, codeExecutable, sourceValid, outputValid, stackValid, poolValid, oneValid, linkValid, stackSource, stackOutput, stackLink, stackPool, stackOne, stackCode, outLink, outPool, outOne, outCode, disjoint, readSource, readStack, readPool, readOne, readLink, writeStack, writeOutput, alignedSource, alignedOutput, alignedStack, returnCanonical, calleeCanonical, resumeCanonical, canonicalInput, oneMatches, doubleCanonical, selectorCanonical, doubleResume, selectorResume, modulusMatches, inverseMatches, curveFirst, curveSecond⟩

example {base : X86.Val} (c : Ambient.Call base) (out : X86.Cpu) (h : Ambient.specification.result c out) :
    pointValue (byteView out.mem) (layout c.cpu).destination =
      coordinates (EthLib.Cryptography.Bls.G1.add (decode (firstPoint c.cpu)) (decode (secondPoint c.cpu))) ∧
    out.regs.get .rax = 0#64 := ⟨h.value, h.status⟩

example {base : X86.Val} (c : Ambient.Call base) (env : c.Environment)
    (events : List Event) (out : X86.Cpu)
    (h : Ambient.specification.scheduled c env events out) :
    Crypto.X86_64.Linked.LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    ∃ serialOut, Crypto.X86_64.Linked.LinkedReplay (family base) c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p := h

example : Stateless.Equal Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.bls_g1_add.requirements := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.bls_g1_add.equal
end CheckADX
