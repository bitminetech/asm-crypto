import Proofs.KzgDomain.RISCVFragments
import Proofs.KzgFrInverse.RISCVFramePath

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_write allPerm_true_iff)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations execute dataGrants_append)
open Crypto.Kzg.FrInverse.RISCV64 (frame saved saveRegisters stackBase reserveStack reserved_effect)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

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


theorem saves_base (s : CPU) : (saves s).base = s.reg 2#5 - 112#64 := by
  unfold saves frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem Invocation.save_word {base : Addr} {s : CPU} (c : Invocation base s) (i : Fin 13) :
    (Access.write (stackBase 0 s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true := by
  have fits : 432 + 112 ≤ (frame s).bytes := by change 544 ≤ 544; decide
  have valid := regionSlice_valid _ _ _ c.frame_valid fits
  have inside := regionSlice_inside _ _ _ c.frame_valid fits
  have stack : stackBase 0 s = (saves s).base := (saves_base s).symm
  have granted := caller_region_write s.mem _ valid (fun p h => c.stackWrite p (inside p h)) (8 * i.val) 8
    (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
  change s.mem.canWrite ((saves s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true at granted
  rw [← stack] at granted
  have aligned : (stackBase 0 s + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0 := by
    have room := c.enoughStack
    have start := c.stackAlign
    change (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat; omega),
      BitVec.toNat_ofNat]
    change ((s.reg 2#5).toNat - 112 + 8 * i.val % 2 ^ 64) % 2 ^ 64 % 8 = 0
    omega
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and, granted]

theorem Invocation.enter_grants {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants rootFragment s := by
  let restCode : List Op := (prepareRoots.drop (Crypto.Kzg.FrInverse.RISCV64.frame 0).length ++ [rootsCall]).filterMap projectWrapper
  have split : rootFragment = Crypto.Kzg.FrInverse.RISCV64.frame 0 ++ restCode := by decide +kernel
  rw [split, dataGrants_append]
  refine ⟨?_, ?_⟩
  · let t := (reserveStack 0).step s
    have stack : t.reg 2#5 = stackBase 0 s := by
      unfold t
      rw [reserved_effect]
      change (s.put 2#5 (stackBase 0 s)).reg 2#5 = _
      rw [Crypto.RISCV64.reg_put]
      rfl
    have mem : t.mem = s.mem := by unfold t; rw [reserved_effect]; rfl
    have bounds : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
    refine ⟨rfl, save_data _ _ _ ?_⟩
    intro slot present
    rw [stack, mem]
    simpa only [Nat.zero_add] using c.save_word ⟨slot.2, bounds slot present⟩
  · exact ⟨rfl, rfl, rfl, trivial⟩

theorem Invocation.wrapper_exec {base : Addr} {s : CPU} (c : Invocation base s) : CodeGrants riscvInstructions base s := by
  refine ⟨c.wrapperAlign, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fit
  exact (allPerm_true_iff _ _ _ _).mp c.wrapperExec i (by change i < byteLength riscvInstructions + 2; omega)

theorem Invocation.first {base : Addr} {s : CPU} (c : Invocation base s) :
    Replay (images base) s (observations rootFragment s) (rootsCall.step (rootsReady s)) := by
  rw [← roots_fragment_exec s]
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay (r := ()) (exact_fragments base).1 pc c.parent_loaded c.wrapper_exec c.enter_grants

end Crypto.Kzg.Domain.RISCV64
