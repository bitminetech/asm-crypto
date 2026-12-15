import Proofs.Secp256k1PublicKey.X86PublicCopy

namespace Crypto.Secp256k1.PublicKey.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.PointAdd.X86_64 (copies)
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem store_scalar_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace storeScalar s = parentTrace storeScalar t := by
  have shape : storeScalar =
    [⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .r8), 4⟩,
     ⟨.mov .q (.mem (fromReg .rsp 8)) (.reg .r9), 5⟩,
     ⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r10), 5⟩,
     ⟨.mov .q (.mem (fromReg .rsp 24)) (.reg .r11), 5⟩] := by decide +kernel
  rw [shape]
  simp [parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    fromReg, Ea.addr, Ea.offset, storeWord_effect, liveS, liveT, BitVec.add_assoc, pc, sp]
  simp [step, Cpu.stopped, liveS, liveT, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setRip, BitVec.add_assoc, pc, sp]

theorem locate_public (disp : Val) {s t : Cpu} (pc : s.rip = t.rip) :
    parentTrace (locate disp) s = parentTrace (locate disp) t := by
  simp [locate, parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, pc]

theorem setup_public {base : Val} {a b : Crypto.Baseline.Authority} {s t : Cpu}
    (c : Entry base a s) (d : Entry base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (yesS : valid (inputValue s) = true) (yesT : valid (inputValue t) = true) :
    parentTrace setupMul (tested s) = parentTrace setupMul (tested t) := by
  have x := prepare_mul c yesS
  have y := prepare_mul d yesT
  have startPC := (accepted_pc c yesS).trans (accepted_pc d yesT).symm
  have startSP : (tested s).regs.get .rsp = (tested t).regs.get .rsp := by rw [x.scalarSP, y.scalarSP, sp]
  have scalarPC : (scalarSaved s).rip = (scalarSaved t).rip := by rw [x.scalar.pc, y.scalar.pc, startPC]
  have scalarSP : (scalarSaved s).regs.get .rsp = (scalarSaved t).regs.get .rsp := by rw [x.scalar.regs, y.scalar.regs, startSP]
  have genPC : (generatorLocated s).rip = (generatorLocated t).rip := by rw [x.generator.pc, y.generator.pc, scalarPC]
  have genSrc : (generatorLocated s).regs.get copyGenerator.fromReg = (generatorLocated t).regs.get copyGenerator.fromReg := by
    change (generatorLocated s).regs.get .rdx = (generatorLocated t).regs.get .rdx
    rw [x.generator.table, y.generator.table, scalarPC]
  have genDst : (generatorLocated s).regs.get copyGenerator.toReg = (generatorLocated t).regs.get copyGenerator.toReg := by
    change (generatorLocated s).regs.get .rsp = (generatorLocated t).regs.get .rsp
    rw [x.generator.regs _ (by decide), y.generator.regs _ (by decide), scalarSP]
  have copyPC : (generatorCopied s).rip = (generatorCopied t).rip := by rw [x.copied.pc, y.copied.pc, genPC]
  have copySP : (generatorCopied s).regs.get .rsp = (generatorCopied t).regs.get .rsp := by
    rw [x.copied.registers _ (by decide), y.copied.registers _ (by decide)]
    exact genDst
  have unitPC : (unitLocated s).rip = (unitLocated t).rip := by rw [x.modulus.pc, y.modulus.pc, copyPC]
  have unitSrc : (unitLocated s).regs.get copyUnit.fromReg = (unitLocated t).regs.get copyUnit.fromReg := by
    change (unitLocated s).regs.get .rdx = (unitLocated t).regs.get .rdx
    rw [x.modulus.table, y.modulus.table, copyPC]
  have unitDst : (unitLocated s).regs.get copyUnit.toReg = (unitLocated t).regs.get copyUnit.toReg := by
    change (unitLocated s).regs.get .rsp = (unitLocated t).regs.get .rsp
    rw [x.modulus.regs _ (by decide), y.modulus.regs _ (by decide), copySP]
  simp only [setupMul, trace_append, Crypto.Poly1305.X86_64.execute_append]
  change parentTrace storeScalar (tested s) ++ parentTrace (locate 0x24e8#64) (scalarSaved s) ++
      parentTrace (copies copyGenerator 8) (generatorLocated s) ++ parentTrace (locate 0x23ca#64) (generatorCopied s) ++
      parentTrace (copies copyUnit 4) (unitLocated s) = _
  rw [store_scalar_public startPC startSP (native_gate c).live (native_gate d).live,
    locate_public _ scalarPC, copies_public _ _ genPC genSrc genDst x.generator.live y.generator.live,
    locate_public _ copyPC, copies_public _ _ unitPC unitSrc unitDst x.modulus.live y.modulus.live]
  rfl

end Crypto.Secp256k1.PublicKey.X86_64
