import Proofs.SHA512OneShot.RISCV64LengthStage
import Proofs.SHA512Block.RISCV64SeedLengthPublicTrace

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute publicPath PublicFlow)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def beforeLength : List Reg := [0, 2, 8, 9, 18]
private def afterLength := (publicPath lengthSetupCore beforeLength).getD []
private def afterStores : List Reg := [0, 2, 7, 8, 9, 18, 28]
private def reverseKnown := (publicPath lengthReverseSetup afterStores).getD []

structure LengthPlacement (s : CPU) where
  setup : SegmentAccess lengthSetupImage lengthSetupCore s (lengthStart s)
  stores : ∀ i : Fin 8, LengthStorePlacement (runLengthStores (lengthStart s) i.val)
  reverseStart : SegmentAccess lengthReverseSetupImage lengthReverseSetup
    (runLengthStores (lengthStart s) 8) (Crypto.SHA512OneShot.RISCV64.reverseStart s)
  reverse : ∀ i : Fin 4, Part lengthReverseCycleImage lengthReverseCycle (runLengthReverse (Crypto.SHA512OneShot.RISCV64.reverseStart s) i.val)

set_option maxRecDepth 8192 in
theorem writeLength_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : LengthPlacement s) (pt : LengthPlacement t) (rs : ScopedPermissions a s.mem)
    (rt : ScopedPermissions b t.mem) (same : PublicFlow beforeLength s t)
    (x y : BitVec 64) (sx : s.mem.read64 (s.reg 8#5 + 64#64) = x) (ty : t.mem.read64 (t.reg 8#5 + 64#64) = y) :
    ∃ es, BorrowedSailTrace a.protected s es (writeEncodedLength s) ∧
      BorrowedSailTrace b.protected t es (writeEncodedLength t) ∧
      PublicFlow beforeLength (writeEncodedLength s) (writeEncodedLength t) ∧ es.length ≤ 800 := by
  have setupFlow : publicPath lengthSetupCore beforeLength = some afterLength := by decide +kernel
  obtain ⟨_, setS, setT, known, setupCount⟩ := borrowedSegment_matchedPublic_count ps.setup pt.setup rs rt
    (by decide +kernel) (by decide +kernel) lengthSetup_decode setupFlow same
  have storeSubset : ∀ r : Reg, r ∈ afterStores → r ∈ afterLength := by decide +kernel
  obtain ⟨_, storesS, storesT, written, storeCount⟩ := seedLengthStores_sailTracePublic_count ps.stores pt.stores
    (rs.preserved setS.permissions) (rt.preserved setT.permissions)
    ⟨known.pc, fun r h => known.regs r (storeSubset r h)⟩ 8 (by decide)
  have startS := setS.append storesS
  have startT := setT.append storesT
  have flow : publicPath lengthReverseSetup afterStores = some reverseKnown := by decide +kernel
  obtain ⟨_, againS, againT, active, reverseCount⟩ := borrowedSegment_matchedPublic_count ps.reverseStart pt.reverseStart
    (rs.preserved startS.permissions) (rt.preserved startT.permissions)
    (by decide +kernel) (by decide +kernel) lengthReverseSetup_decode flow written
  have midS := startS.append againS
  have midT := startT.append againT
  have reversal : ∀ r : Reg, r ∈ [0, 7, 28] → r ∈ reverseKnown := by decide +kernel
  obtain ⟨_, reversedS, reversedT, _, count⟩ := seedLengthReverse_sailTracePublic_count ps.reverse pt.reverse
    (rs.preserved midS.permissions) (rt.preserved midT.permissions)
    ⟨active.pc, fun r h => active.regs r (reversal r h)⟩ 4 (by decide)
  have a := writeEncodedLength_result s x sx
  have b := writeEncodedLength_result t y ty
  have shared : PublicFlow beforeLength (writeEncodedLength s) (writeEncodedLength t) := by
    refine ⟨a.cursor.trans ((congrArg (· + 98#64) same.pc).trans b.cursor.symm), ?_⟩
    intro r which
    by_cases rz : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · have keeps : ∀ r : Reg, r ≠ 0#5 → r ∈ beforeLength → SeedFrameRegister r := by
        intro q notZero present
        simp only [beforeLength, List.mem_cons, List.not_mem_nil, or_false] at present
        rcases present with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (notZero rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      exact (a.regs r (keeps r rz which)).trans ((same.regs r which).trans (b.regs r (keeps r rz which)).symm)
  refine ⟨_, midS.append reversedS, midT.append reversedT, shared, ?_⟩
  simp only [List.length_append, setupCount, reverseCount]
  have budget : lengthSetupCore.length + lengthReverseSetup.length ≤ 32 := by decide +kernel
  omega

end Crypto.SHA512OneShot.RISCV64
