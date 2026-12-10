import Proofs.BlsG1Neg.RISCV64ActualReturn
import Proofs.BlsG1Neg.RISCV64ActualPrefixGrants

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.RISCV64 (saved)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.ARM64.Imported (caller_region_read)

open Crypto.RISCV64 (Addr CPU Reg Access InRegion)
open Crypto.Poly1305.RISCV64 (DataGrants dataGrants_append execute align_link)
open Crypto.X25519.Add.RISCV64 (scalar)

private theorem restored_load (s : CPU) (r : Reg) (i : Nat) :
    (scalar (.load .double r 2 (BitVec.ofNat 64 (48 + 8 * i))) 2).step s =
      (s.advance 2).put r (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i))) := rfl

private theorem restore_data (s : CPU) (slots : List (Reg × Nat))
    (keep : ∀ slot ∈ slots, slot.1 ≠ 2#5)
    (read : ∀ slot ∈ slots, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * slot.2)) .double).permitted s.mem = true) :
    DataGrants (restoreLoads slots) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot tail ih =>
    obtain ⟨reg, i⟩ := slot
    let next := (s.advance 2).put reg (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i)))
    have addr : next.reg 2#5 = s.reg 2#5 := by
      simp only [next, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
      exact if_neg (Ne.symm (keep (reg, i) List.mem_cons_self))
    have observed := read (reg, i) List.mem_cons_self
    have other : DataGrants (restoreLoads tail) next := by
      apply ih next (fun slot h => keep slot (List.mem_cons_of_mem _ h))
      intro slot h
      rw [addr]
      exact read slot (List.mem_cons_of_mem _ h)
    refine ⟨?_, other⟩
    change (Access.read (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * i)) .double).permitted s.mem && true = true
    simp [observed]

private theorem epilogue_data (s : CPU)
    (aligned : (s.reg 2#5).toNat % 8 = 0) (readable : s.mem.canRead (s.reg 2#5) 112 = true) :
    DataGrants afterCall s := by
  have start : (clearStatus s).reg 2#5 = s.reg 2#5 := by
    change (s.put 10#5 0#64).reg 2#5 = _
    simp (config := {decide := true})
  have restored : DataGrants (restoreLoads frameSaved.zipIdx) (clearStatus s) := by
    apply restore_data _ _ (by decide +kernel)
    intro slot seen
    have bound : slot.2 < 3 := by
      have all := List.all_eq_true.mp (show (frameSaved.zipIdx.all (fun p => decide (p.2 < 3))) = true by decide +kernel)
      exact of_decide_eq_true (all slot seen)
    have fits : InRegion (s.reg 2#5) 112 (s.reg 2#5 + BitVec.ofNat 64 (48 + 8 * slot.2)) .double := by
      refine ⟨48 + 8 * slot.2, ?_, ?_, rfl⟩
      · change 48 + 8 * slot.2 + 8 ≤ 112
        omega
      · change (48 + 8 * slot.2) % 8 = 0
        omega
    rw [start]
    have equalMem : (clearStatus s).mem = s.mem := rfl
    rw [equalMem]
    exact fits.permitted_read aligned readable
  have split : afterCall = [scalar (.addi 10 0 0) 2] ++
      (restoreLoads frameSaved.zipIdx ++ [scalar (.addi 2 2 112) 2, scalar .ret 2]) := rfl
  have status : execute [scalar (.addi 10 0 0) 2] s = clearStatus s := status_instruction s
  rw [split, dataGrants_append, status, dataGrants_append]
  exact ⟨⟨rfl, True.intro⟩, restored, ⟨rfl, rfl, True.intro⟩⟩

theorem epilogue_grants {base : Addr} (c : Invocation base) :
    DataGrants afterCall (afterFp c.cpu) := by
  have child := c.childSerial
  have readable : c.cpu.mem.canRead (frameBase c.cpu) 112 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.frameExtent
      (fun p h => c.readable p (.inr (.inl h))) 0 112 (show 0 + 112 ≤ 112 by decide)
  apply epilogue_data _ ?_ ?_
  · rw [child.2.2.1, frameBase, BitVec.sub_eq_add_neg, BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod]
    have even : (c.cpu.reg 2#5).toNat % 8 = 0 := by have := c.stackAligned; omega
    rw [even]; rfl
  · rw [child.2.2.1, child.1, c.memory_prepared]
    unfold Crypto.BlsFpNeg.RISCV64.Standard.Actual.writeResult writeCoordinate frameMemory
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
      (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
        (writeWords_canRead _ _ _ _ _ _ readable))))

end Crypto.BlsG1Neg.RISCV64Actual
