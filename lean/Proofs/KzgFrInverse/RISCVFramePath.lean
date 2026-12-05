import Proofs.KzgFrInverse.RISCVInvocation
import Proofs.KzgFrInverse.RISCVFragments

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)

inductive FrameSite where
  | inverse | power

def FrameSite.routine : FrameSite → Routine
  | .inverse => .inverse
  | .power => .power

def FrameSite.locals : FrameSite → Nat
  | .inverse => 0
  | .power => 64

def FrameSite.exitOffset : FrameSite → Nat
  | .inverse => 0x28
  | .power => 0xca

set_option maxRecDepth 8192 in
theorem FrameSite.checked (site : FrameSite) :
    checkFragment site.routine 0 (frame site.locals) = true ∧
    checkFragment site.routine site.exitOffset (epilogue site.locals) = true := by
  cases site <;> decide +kernel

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

theorem FrameSite.enter (site : FrameSite) {base : Addr} {s : CPU}
    (pc : s.pc = site.routine.address base)
    (code : LinkedCodeLoaded base s.mem)
    (exec : CodeGrants site.routine.bytes (site.routine.address base) s)
    (writes : ∀ i : Fin 13, (Access.write (stackBase site.locals s + BitVec.ofNat 64 (site.locals + 8 * i.val)) .double).permitted s.mem = true) :
    LinkedReplay base s (observations (frame site.locals) s) (framed site.locals s) := by
  have stack : ((reserveStack site.locals).step s).reg 2#5 = stackBase site.locals s := by
    rw [reserved_effect]
    change (s.put 2#5 (stackBase site.locals s)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put]
    rfl
  have mem : ((reserveStack site.locals).step s).mem = s.mem := by rw [reserved_effect]; rfl
  have bound : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  have data : DataGrants (frame site.locals) s := by
    refine ⟨rfl, save_data _ _ _ ?_⟩
    intro pair member
    rw [stack, mem]
    exact writes ⟨pair.2, bound pair member⟩
  have entry : s.pc = site.routine.address base + BitVec.ofNat 64 0 := by simpa using pc
  have path := fragment_replay site.checked.1 entry code exec data
  rwa [frame_effect] at path

theorem FrameSite.exit (site : FrameSite) {base : Addr} {s : CPU}
    (pc : s.pc = site.routine.address base + BitVec.ofNat 64 site.exitOffset)
    (code : LinkedCodeLoaded base s.mem)
    (exec : CodeGrants site.routine.bytes (site.routine.address base) s)
    (reads : ∀ i : Fin 13, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (site.locals + 8 * i.val)) .double).permitted s.mem = true) :
    LinkedReplay base s (observations (epilogue site.locals) s) (afterFrame site.locals s) := by
  have bound : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  have data : DataGrants (epilogue site.locals) s :=
    restore_data _ _ _ (by decide +kernel) (fun pair member => reads ⟨pair.2, bound pair member⟩)
  have path := fragment_replay site.checked.2 pc code exec data
  rwa [frame_exit] at path

end Crypto.Kzg.FrInverse.RISCV64
