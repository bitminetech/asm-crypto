import Proofs.KzgFrPow.RISCVReturn
import Proofs.KzgFrPow.RISCVFragments

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)

def statusZero : Op := scalar (.addi 10 0 0#64) 2

set_option maxRecDepth 8192 in
theorem frame_checked :
    checkFragment .power 0 (frame 96) = true ∧
      checkFragment .power 0xe6 [statusZero] = true ∧
      checkFragment .power 0xe8 (epilogue 96) = true := by decide +kernel

private theorem access_after (op : Op) (s : CPU) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted (op.step s).mem = true := by
  cases op
  · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ s access allowed
  · exact allowed

private theorem save_data (n : Nat) (slots : List (Reg × Nat)) (s : CPU)
    (granted : ∀ slot ∈ slots,
      (Access.write (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem = true) :
    DataGrants (saveRegisters n slots) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot tail ih =>
    let store := scalar (.store .double slot.1 2 (BitVec.ofNat 64 (n + 8 * slot.2))) 2
    change ((store.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (saveRegisters n tail) (store.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem && true = true
      simpa using granted slot List.mem_cons_self
    · intro next member
      have stack : (store.step s).reg 2#5 = s.reg 2#5 := rfl
      rw [stack]
      exact access_after store s _ (granted next (List.mem_cons_of_mem _ member))

private theorem restore_data (n : Nat) (slots : List (Reg × Nat)) (s : CPU)
    (safe : ∀ slot ∈ slots, slot.1 ≠ 2#5)
    (granted : ∀ slot ∈ slots,
      (Access.read (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem = true) :
    DataGrants (restoreLoads n slots ++
      [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation n))) 2, scalar .ret 2]) s := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons slot tail ih =>
    let read := scalar (.load .double slot.1 2 (BitVec.ofNat 64 (n + 8 * slot.2))) 2
    change ((read.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (restoreLoads n tail ++ [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation n))) 2, scalar .ret 2])
        (read.step s)
    refine ⟨?_, ih _ (fun rest present => safe rest (List.mem_cons_of_mem _ present)) ?_⟩
    · change (Access.read (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem && true = true
      simpa using granted slot List.mem_cons_self
    · intro next member
      have stack : (read.step s).reg 2#5 = s.reg 2#5 := by
        change ((s.advance 2).put slot.1 _).reg 2#5 = _
        rw [Crypto.RISCV64.reg_put, if_neg (Ne.symm (safe slot List.mem_cons_self))]
        rfl
      rw [stack]
      exact access_after read s _ (granted next (List.mem_cons_of_mem _ member))

theorem enter_path {base : Addr} {s : CPU}
    (pc : s.pc = (Routine.power.address base))
    (code : LinkedCodeLoaded base s.mem)
    (exec : CodeGrants Routine.power.bytes ((Routine.power.address base)) s)
    (writes : ∀ i : Fin 13, (Access.write (stackBase 96 s + BitVec.ofNat 64 (96 + 8 * i.val)) .double).permitted s.mem = true) :
    LinkedReplay base s (observations (frame 96) s) (framed 96 s) := by
  have stack : ((reserveStack 96).step s).reg 2#5 = stackBase 96 s := by
    rw [reserved_effect]
    change (s.put 2#5 (stackBase 96 s)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put]
    rfl
  have mem : ((reserveStack 96).step s).mem = s.mem := by rw [reserved_effect]; rfl
  have bound : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  have data : DataGrants (frame 96) s := by
    refine ⟨rfl, save_data _ _ _ ?_⟩
    intro pair member
    rw [stack, mem]
    exact writes ⟨pair.2, bound pair member⟩
  have entry : s.pc = (Routine.power.address base) + BitVec.ofNat 64 0 := by simpa using pc
  have path := fragment_replay frame_checked.1 entry code exec data
  rwa [frame_effect] at path

theorem exit_path {base : Addr} {s : CPU}
    (pc : s.pc = (Routine.power.address base) + BitVec.ofNat 64 0xe8)
    (code : LinkedCodeLoaded base s.mem)
    (exec : CodeGrants Routine.power.bytes ((Routine.power.address base)) s)
    (reads : ∀ i : Fin 13, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (96 + 8 * i.val)) .double).permitted s.mem = true) :
    LinkedReplay base s (observations (epilogue 96) s) (afterFrame 96 s) := by
  have bound : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  have data : DataGrants (epilogue 96) s :=
    restore_data _ _ _ (by decide +kernel) (fun pair member => reads ⟨pair.2, bound pair member⟩)
  have path := fragment_replay frame_checked.2.2 pc code exec data
  rwa [frame_exit] at path

end Crypto.Kzg.FrPow.RISCV64
