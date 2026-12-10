import Proofs.BlsG1Uncompress.RISCVSignNegate
import Proofs.BlsG1Uncompress.RISCVFiniteOutputReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)

theorem sign_negate_return {base : Addr} {s t readyS readyT : CPU} {seen : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren)
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = signStandardResume base) (pcT : readyT.pc = signStandardResume base)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5) (sameOutput : s.reg 18#5 = t.reg 18#5)
    (outputS : readyS.reg 18#5 = s.reg 18#5) (outputT : readyT.reg 18#5 = t.reg 18#5)
    (header : readyS.reg 19#5 = readyT.reg 19#5)
    (sign : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = readyT.mem.read64 (readyT.reg 2#5 + 192#64))
    (different : readyS.mem.read64 (readyS.reg 2#5 + 192#64) ≠ ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : (Access.read (s.reg 2#5 + 192#64) .double).permitted s.mem = true)
    (readsT : (Access.read (t.reg 2#5 + 192#64) .double).permitted t.mem = true)
    (negS : NegStandardResources base s) (negT : NegStandardResources base t)
    (tailS : FiniteZAccess base s) (tailT : FiniteZAccess base t)
    (oneS : ∀ i < 48, let p := s.mem.perm (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 i); (p.w && !p.x) = false)
    (oneT : ∀ i < 48, let p := t.mem.perm (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 i); (p.w && !p.x) = false)
    (xS xT yS yT : Nat)
    (rootS : Crypto.BlsFpSqrt.reference xS = some yS) (rootT : Crypto.BlsFpSqrt.reference xT = some yT)
    (valS : (memoryWords readyS (s.reg 2#5 + 48#64)).value = yS)
    (valT : (memoryWords readyT (t.reg 2#5 + 48#64)).value = yT) :
    ∃ events outS outT,
      events.length ≤ seen.length + 5800 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5 + 48#64)).bytes =
        EthLib.Base.ByteOrder.toLE 48 (Crypto.BlsFpNeg.ethlibReference (EthLib.Base.ByteOrder.toLE 48 yS)) ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5 + 48#64)).bytes =
        EthLib.Base.ByteOrder.toLE 48 (Crypto.BlsFpNeg.ethlibReference (EthLib.Base.ByteOrder.toLE 48 yT)) ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.reg 2#5 = s.reg 2#5 + 320#64 ∧ outT.reg 2#5 = t.reg 2#5 + 320#64 ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5)).bytes = (Crypto.BlsFpNeg.ARM64.readWords readyS.mem (s.reg 2#5)).bytes ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5)).bytes = (Crypto.BlsFpNeg.ARM64.readWords readyT.mem (t.reg 2#5)).bytes ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5 + 96#64)).bytes = (Crypto.BlsFpNeg.ARM64.readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5 + 96#64)).bytes = (Crypto.BlsFpNeg.ARM64.readWords t.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes ∧
      RestoredSlots (s.reg 2#5) outS ∧ RestoredSlots (t.reg 2#5) outT := by
  obtain ⟨a, midS, midT, aLen, frontS, frontT, yValS, yValT, _, _, retS, retT, spS, spT, ptrS, ptrT, frameS, frameT⟩ :=
    sign_negate_reference member runS runT pcS pcT stackS stackT sameStack header sign different imageS imageT entryS entryT
      readsS readsT negS negT xS xT yS yT rootS rootT valS valT
  have aligned : (negStandardResume base).toNat % 2 = 0 := by
    have h := entryS.align
    simp only [negStandardResume, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
    omega
  have ret := Crypto.HMACSHA256.RISCV64.aligned_link (negStandardResume base) aligned
  have ret64 : negStandardResume base &&& ~~~(1#64) = negStandardResume base := by simpa using ret
  have posS : midS.pc = base + 0x16e#64 := by rw [retS, ret64]; rfl
  have posT : midT.pc = base + 0x16e#64 := by rw [retT, ret64]; rfl
  have outS : midS.reg 18#5 = s.reg 18#5 := ptrS.trans outputS
  have outT : midT.reg 18#5 = t.reg 18#5 := ptrT.trans outputT
  have flow : PublicFlow [0#5, 2#5, 18#5] midS midT := by
    refine ⟨posS.trans posT.symm, ?_⟩
    intro r hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact spS.trans (sameStack.trans spT.symm)
    · exact outS.trans (sameOutput.trans outT.symm)
  obtain ⟨is, es⟩ := frontS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_wrapper imageT entryT
  have tailAccessS := finite_z_access_after tailS frontS spS outS
  have tailAccessT := finite_z_access_after tailT frontT spT outT
  obtain ⟨b, bLen, backS, backT, coordS, coordT, statusS, statusT, endS, endT, slotsS, slotsT⟩ :=
    finite_output_return_paired posS posT is it es et flow (spS.trans (sameStack.trans spT.symm))
      (outS.trans (sameOutput.trans outT.symm)) tailAccessS tailAccessT
  have upperS : (midS.reg 2#5).toNat + 144 ≤ 2^64 := by rw [spS]; have h := negS.upper; omega
  have upperT : (midT.reg 2#5).toNat + 144 ≤ 2^64 := by rw [spT]; have h := negT.upper; omega
  have zS := finite_z_values base midS posS upperS tailAccessS
  have zT := finite_z_values base midT posT upperT tailAccessT
  rw [spS] at zS
  rw [spT] at zT
  have oneFrameS := frontS.readonly_limbs (base + BitVec.ofNat 64 riscvOneDelta) oneS
  have oneFrameT := frontT.readonly_limbs (base + BitVec.ofNat 64 riscvOneDelta) oneT
  change Crypto.BlsFpNeg.ARM64.readWords midS.mem _ = Crypto.BlsFpNeg.ARM64.readWords s.mem _ at oneFrameS
  change Crypto.BlsFpNeg.ARM64.readWords midT.mem _ = Crypto.BlsFpNeg.ARM64.readWords t.mem _ at oneFrameT
  have zbytesS := coordS (2 : Fin 3)
  have zbytesT := coordT (2 : Fin 3)
  simp only [show (2 : Fin 3).val = 2 by rfl] at zbytesS zbytesT
  change (Crypto.BlsFpNeg.ARM64.readWords _ (midS.reg 18#5 + 96#64)).bytes = _ at zbytesS
  change (Crypto.BlsFpNeg.ARM64.readWords _ (midT.reg 18#5 + 96#64)).bytes = _ at zbytesT
  rw [outS, spS, zS.2.2, oneFrameS] at zbytesS
  rw [outT, spT, zT.2.2, oneFrameT] at zbytesT
  have xbytesS := coordS (0 : Fin 3)
  have xbytesT := coordT (0 : Fin 3)
  simp only [show (0 : Fin 3).val = 0 by rfl, Nat.mul_zero, BitVec.add_zero] at xbytesS xbytesT
  rw [outS, spS, zS.1] at xbytesS
  rw [outT, spT, zT.1] at xbytesT
  have bytesS := coordS (1 : Fin 3)
  have bytesT := coordT (1 : Fin 3)
  simp only [show (1 : Fin 3).val = 1 by rfl, Nat.mul_one] at bytesS bytesT
  rw [outS, spS, zS.2.1] at bytesS
  rw [outT, spT, zT.2.1] at bytesT
  rw [frameS] at xbytesS
  rw [frameT] at xbytesT
  have valueBytesS := sign_input_bytes _ _ yValS
  have valueBytesT := sign_input_bytes _ _ yValT
  change (Crypto.BlsFpNeg.ARM64.readWords midS.mem (s.reg 2#5 + 48#64)).bytes = _ at valueBytesS
  change (Crypto.BlsFpNeg.ARM64.readWords midT.mem (t.reg 2#5 + 48#64)).bytes = _ at valueBytesT
  rw [valueBytesS] at bytesS
  rw [valueBytesT] at bytesT
  exact ⟨_, _, _, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, bytesS, bytesT, statusS, statusT,
    by simpa only [spS] using endS, by simpa only [spT] using endT, xbytesS, xbytesT, zbytesS, zbytesT,
    by simpa only [spS] using slotsS, by simpa only [spT] using slotsT⟩

theorem sign_match_return {base : Addr} {s t readyS readyT : CPU} {seen : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = signStandardResume base) (pcT : readyT.pc = signStandardResume base)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5) (sameOutput : s.reg 18#5 = t.reg 18#5)
    (outputS : readyS.reg 18#5 = s.reg 18#5) (outputT : readyT.reg 18#5 = t.reg 18#5)
    (header : readyS.reg 19#5 = readyT.reg 19#5)
    (sign : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = readyT.mem.read64 (readyT.reg 2#5 + 192#64))
    (matching : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : (Access.read (s.reg 2#5 + 192#64) .double).permitted s.mem = true)
    (readsT : (Access.read (t.reg 2#5 + 192#64) .double).permitted t.mem = true)
    (upperS : (s.reg 2#5).toNat + 144 ≤ 2^64) (upperT : (t.reg 2#5).toNat + 144 ≤ 2^64)
    (tailS : FiniteZAccess base s) (tailT : FiniteZAccess base t)
    (oneS : ∀ i < 48, let p := s.mem.perm (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 i); (p.w && !p.x) = false)
    (oneT : ∀ i < 48, let p := t.mem.perm (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 i); (p.w && !p.x) = false)
    (yS yT : Nat)
    (valS : (memoryWords readyS (s.reg 2#5 + 48#64)).value = yS)
    (valT : (memoryWords readyT (t.reg 2#5 + 48#64)).value = yT) :
    ∃ events outS outT,
      events.length ≤ seen.length + 500 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5 + 48#64)).bytes =
        EthLib.Base.ByteOrder.toLE 48 yS ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5 + 48#64)).bytes =
        EthLib.Base.ByteOrder.toLE 48 yT ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.reg 2#5 = s.reg 2#5 + 320#64 ∧ outT.reg 2#5 = t.reg 2#5 + 320#64 ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5)).bytes = (Crypto.BlsFpNeg.ARM64.readWords readyS.mem (s.reg 2#5)).bytes ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5)).bytes = (Crypto.BlsFpNeg.ARM64.readWords readyT.mem (t.reg 2#5)).bytes ∧
      (Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 18#5 + 96#64)).bytes = (Crypto.BlsFpNeg.ARM64.readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes ∧
      (Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 18#5 + 96#64)).bytes = (Crypto.BlsFpNeg.ARM64.readWords t.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes ∧
      RestoredSlots (s.reg 2#5) outS ∧ RestoredSlots (t.reg 2#5) outT := by
  obtain ⟨a, midS, midT, aLen, frontS, frontT, dest, _, spS, spT, memS, memT, ptrS, ptrT⟩ :=
    sign_dispatch_after runS runT pcS pcT stackS stackT sameStack header sign imageS imageT entryS entryT readsS readsT
  obtain ⟨posS, posT⟩ := dest matching
  have outS : midS.reg 18#5 = s.reg 18#5 := ptrS.trans outputS
  have outT : midT.reg 18#5 = t.reg 18#5 := ptrT.trans outputT
  have flow : PublicFlow [0#5, 2#5, 18#5] midS midT := by
    refine ⟨posS.trans posT.symm, ?_⟩
    intro r hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact spS.trans (sameStack.trans spT.symm)
    · exact outS.trans (sameOutput.trans outT.symm)
  obtain ⟨is, es⟩ := frontS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_wrapper imageT entryT
  have tailAccessS := finite_z_access_after tailS frontS spS outS
  have tailAccessT := finite_z_access_after tailT frontT spT outT
  obtain ⟨b, bLen, backS, backT, coordS, coordT, statusS, statusT, endS, endT, slotsS, slotsT⟩ :=
    finite_output_return_paired posS posT is it es et flow (spS.trans (sameStack.trans spT.symm))
      (outS.trans (sameOutput.trans outT.symm)) tailAccessS tailAccessT
  have zS := finite_z_values base midS posS (by rw [spS]; exact upperS) tailAccessS
  have zT := finite_z_values base midT posT (by rw [spT]; exact upperT) tailAccessT
  rw [spS] at zS
  rw [spT] at zT
  have oneFrameS := frontS.readonly_limbs (base + BitVec.ofNat 64 riscvOneDelta) oneS
  have oneFrameT := frontT.readonly_limbs (base + BitVec.ofNat 64 riscvOneDelta) oneT
  change Crypto.BlsFpNeg.ARM64.readWords midS.mem _ = Crypto.BlsFpNeg.ARM64.readWords s.mem _ at oneFrameS
  change Crypto.BlsFpNeg.ARM64.readWords midT.mem _ = Crypto.BlsFpNeg.ARM64.readWords t.mem _ at oneFrameT
  have zbytesS := coordS (2 : Fin 3)
  have zbytesT := coordT (2 : Fin 3)
  simp only [show (2 : Fin 3).val = 2 by rfl] at zbytesS zbytesT
  change (Crypto.BlsFpNeg.ARM64.readWords _ (midS.reg 18#5 + 96#64)).bytes = _ at zbytesS
  change (Crypto.BlsFpNeg.ARM64.readWords _ (midT.reg 18#5 + 96#64)).bytes = _ at zbytesT
  rw [outS, spS, zS.2.2, oneFrameS] at zbytesS
  rw [outT, spT, zT.2.2, oneFrameT] at zbytesT
  have xbytesS := coordS (0 : Fin 3)
  have xbytesT := coordT (0 : Fin 3)
  simp only [show (0 : Fin 3).val = 0 by rfl, Nat.mul_zero, BitVec.add_zero] at xbytesS xbytesT
  rw [outS, spS, zS.1] at xbytesS
  rw [outT, spT, zT.1] at xbytesT
  have bytesS := coordS (1 : Fin 3)
  have bytesT := coordT (1 : Fin 3)
  simp only [show (1 : Fin 3).val = 1 by rfl, Nat.mul_one] at bytesS bytesT
  rw [outS, spS, zS.2.1, memS] at bytesS
  rw [outT, spT, zT.2.1, memT] at bytesT
  rw [memS] at xbytesS
  rw [memT] at xbytesT
  have valueBytesS := sign_input_bytes _ _ valS
  have valueBytesT := sign_input_bytes _ _ valT
  change (Crypto.BlsFpNeg.ARM64.readWords readyS.mem (s.reg 2#5 + 48#64)).bytes = _ at valueBytesS
  change (Crypto.BlsFpNeg.ARM64.readWords readyT.mem (t.reg 2#5 + 48#64)).bytes = _ at valueBytesT
  rw [valueBytesS] at bytesS
  rw [valueBytesT] at bytesT
  exact ⟨_, _, _, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, bytesS, bytesT, statusS, statusT,
    by simpa only [spS] using endS, by simpa only [spT] using endT, xbytesS, xbytesT, zbytesS, zbytesT,
    by simpa only [spS] using slotsS, by simpa only [spT] using slotsT⟩

end Crypto.BlsG1Uncompress.RISCV64
