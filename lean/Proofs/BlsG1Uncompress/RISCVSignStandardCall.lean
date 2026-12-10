import Proofs.BlsG1Uncompress.RISCVSignStandardPair
import Proofs.BlsG1Uncompress.RISCVSignStandardGeometry
import Proofs.BlsG1Uncompress.RISCVExtendedReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSignBit.RISCV64.StandardCall
open Crypto.BlsFpCanonical.RISCV64.StandardCall (savedReg)

theorem sign_entered_saved (base : Addr) (s : CPU) (r : Crypto.RISCV64.Reg)
    (kept : ∀ op ∈ signStandardSetup, op.registerTarget ≠ some r) (notLink : r ≠ 1#5) :
    (signStandardEntered base s).reg r = s.reg r := by
  have setup : (Crypto.BlsFp2Sgn0.RISCV64.execute signStandardSetup s).reg r = s.reg r := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ kept
  have ne : 1 ≠ r.toNat := by
    intro h; apply notLink; apply BitVec.eq_of_toNat_eq; simpa using h.symm
  unfold signStandardEntered
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]
  have ne' : (1#5).toNat ≠ r.toNat := ne
  simp only [ne', ↓reduceIte]
  simpa only [Crypto.RISCV64.CPU.reg] using setup

attribute [local irreducible] signStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute


theorem sign_x_frame {base : Addr} {s out : CPU}
    (h : StandardSignCaller (signStandardTarget base) (signStandardEntered base s))
    (upper : (s.reg 2#5).toNat + 200 ≤ 2^64)
    (frame : ∀ p, ¬(scope (signStandardTarget base) (signChild h).cpu).exclusive p →
      out.mem.cells p = (signStandardEntered base s).mem.cells p) :
    readLimbs out.mem (s.reg 2#5) = readLimbs s.mem (s.reg 2#5) := by
  have regs := sign_standard_entered base s
  have room : 400 ≤ (s.reg 2#5).toNat := by simpa only [regs.2.2.1] using h.stackRoom
  have sub : (s.reg 2#5 - 400#64).toNat = (s.reg 2#5).toNat - 400 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 400 room
  have add192 : (s.reg 2#5 + 192#64).toNat = (s.reg 2#5).toNat + 192 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  apply sign_limbs_from_cells
  intro i hi
  have addi : (s.reg 2#5 + BitVec.ofNat 64 i).toNat = (s.reg 2#5).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega : i < 2^64)]; apply Nat.mod_eq_of_lt; omega
  have f := frame (s.reg 2#5 + BitVec.ofNat 64 i)
  simp only [signChild, sign_scope_view] at f
  have away : ¬((outputRegion (signStandardEntered base s)).Contains (s.reg 2#5 + BitVec.ofNat 64 i) ∨
      (stackRegion (signStandardEntered base s)).Contains (s.reg 2#5 + BitVec.ofNat 64 i)) := by
    simp only [outputRegion, stackRegion, Crypto.Baseline.Region.Contains, regs.2.2.1, regs.2.2.2.2.1, add192, sub, addi]
    omega
  simpa only [regs.2.2.2.2.2] using f away

theorem sign_standard_call_trace {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (signMember : (Crypto.BlsFpSignBit.Standard.riscvInstructions, signStandardTarget base) ∈ polyChildren)
    (canonicalMember : (Crypto.BlsFpCanonical.Standard.riscvInstructions, canonicalBase (signStandardTarget base)) ∈ polyChildren)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (canonicalBase (signStandardTarget base))) ∈ polyChildren)
    (pcS : s.pc = base + 0x134#64) (pcT : t.pc = base + 0x134#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (upperS : (s.reg 2#5).toNat + 200 ≤ 2^64) (upperT : (t.reg 2#5).toNat + 200 ≤ 2^64)
    (hs : StandardSignCaller (signStandardTarget base) (signStandardEntered base s))
    (ht : StandardSignCaller (signStandardTarget base) (signStandardEntered base t)) :
    ∃ events outS outT,
      events.length ≤ 5200 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      outS.mem.read64 (s.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (readLimbs s.mem (s.reg 2#5 + 48#64)).bytes ∧
      outT.mem.read64 (t.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (readLimbs t.mem (t.reg 2#5 + 48#64)).bytes ∧
      readLimbs outS.mem (s.reg 2#5 + 48#64) = readLimbs s.mem (s.reg 2#5 + 48#64) ∧
      readLimbs outT.mem (t.reg 2#5 + 48#64) = readLimbs t.mem (t.reg 2#5 + 48#64) ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = signStandardResume base ∧ outT.pc = signStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      outS.reg 19#5 = s.reg 19#5 ∧ outT.reg 19#5 = t.reg 19#5 ∧
      readLimbs outS.mem (s.reg 2#5) = readLimbs s.mem (s.reg 2#5) ∧
      readLimbs outT.mem (t.reg 2#5) = readLimbs t.mem (t.reg 2#5) := by
  have regsS := sign_standard_entered base s
  have regsT := sign_standard_entered base t
  have stackChild : (signStandardEntered base s).reg 2#5 = (signStandardEntered base t).reg 2#5 :=
    regsS.2.2.1.trans (stack.trans regsT.2.2.1.symm)
  have input : (inputRegion (signStandardEntered base s)).base = (inputRegion (signStandardEntered base t)).base := by
    simp only [inputRegion, regsS.2.2.2.1, regsT.2.2.2.1, stack]
  have output : (outputRegion (signStandardEntered base s)).base = (outputRegion (signStandardEntered base t)).base := by
    simp only [outputRegion, regsS.2.2.2.2.1, regsT.2.2.2.2.1, stack]
  have link : (signStandardEntered base s).reg 1#5 = (signStandardEntered base t).reg 1#5 :=
    regsS.2.1.trans regsT.2.1.symm
  obtain ⟨a, aLen, preS, preT⟩ := sign_standard_entry_trace s t pcS pcT imageS imageT entryS entryT
  obtain ⟨b, outS, outT, bLen, runS, runT, valueS, valueT, codeS, codeT, returnS, returnT, stackS, stackT, savedS, savedT, frameS, frameT⟩ :=
    sign_standard_paired hs ht stackChild input output link signMember canonicalMember mulMember
  have pathS : ExtendedReplay base polyChildren scalarChildren s (a ++ b) outS := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly (preS.linked.append runS) (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have pathT : ExtendedReplay base polyChildren scalarChildren t (a ++ b) outT := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly (preT.linked.append runT) (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have preservedS : readLimbs outS.mem (s.reg 2#5 + 48#64) = readLimbs s.mem (s.reg 2#5 + 48#64) := by
    apply sign_limbs_from_cells
    intro i hi
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ hs.inputValid i hi
    have cell := sign_input_preserved hs frameS _ hit
    simpa only [inputRegion, regsS.2.2.2.1, regsS.2.2.2.2.2] using cell
  have preservedT : readLimbs outT.mem (t.reg 2#5 + 48#64) = readLimbs t.mem (t.reg 2#5 + 48#64) := by
    apply sign_limbs_from_cells
    intro i hi
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ ht.inputValid i hi
    have cell := sign_input_preserved ht frameT _ hit
    simpa only [inputRegion, regsT.2.2.2.1, regsT.2.2.2.2.2] using cell
  refine ⟨_, outS, outT, (by simp only [List.length_append]; omega), pathS, pathT, ?_, ?_, preservedS, preservedT, codeS, codeT,
    returnS.trans regsS.2.1, returnT.trans regsT.2.1,
    stackS.trans regsS.2.2.1, stackT.trans regsT.2.2.1, ?_, ?_, ?_, ?_, sign_x_frame hs upperS frameS, sign_x_frame ht upperT frameT⟩
  · simpa only [inputRegion, outputRegion, regsS.2.2.2.1, regsS.2.2.2.2.1, regsS.2.2.2.2.2] using valueS
  · simpa only [inputRegion, outputRegion, regsT.2.2.2.1, regsT.2.2.2.2.1, regsT.2.2.2.2.2] using valueT
  · simpa [savedReg, Crypto.BlsFpCanonical.RISCV64.StandardCall.saved, sign_entered_saved base s 18#5 (by decide +kernel) (by decide)] using savedS (3 : Fin 13)
  · simpa [savedReg, Crypto.BlsFpCanonical.RISCV64.StandardCall.saved, sign_entered_saved base t 18#5 (by decide +kernel) (by decide)] using savedT (3 : Fin 13)
  · simpa [savedReg, Crypto.BlsFpCanonical.RISCV64.StandardCall.saved, sign_entered_saved base s 19#5 (by decide +kernel) (by decide)] using savedS (4 : Fin 13)
  · simpa [savedReg, Crypto.BlsFpCanonical.RISCV64.StandardCall.saved, sign_entered_saved base t 19#5 (by decide +kernel) (by decide)] using savedT (4 : Fin 13)

end Crypto.BlsG1Uncompress.RISCV64
