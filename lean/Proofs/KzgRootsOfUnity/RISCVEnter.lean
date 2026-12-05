import Proofs.KzgRootsOfUnity.RISCVRegions
import Proofs.KzgFrInverse.RISCVFramePath

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Kzg.FrInverse.RISCV64
  (allocation frame stackBase reserveStack reserved_effect saveRegisters saved framed entered_frame_matches)

private theorem frame_stores (n : Nat) (slots : List (Reg × Nat)) (s : CPU)
    (granted : ∀ slot ∈ slots,
      (Access.write (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem = true) :
    DataGrants ((saveRegisters n slots).map Op.core) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot tail ih =>
    let store := scalar (.store .double slot.1 2 (BitVec.ofNat 64 (n + 8 * slot.2))) 2
    change ((store.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants ((saveRegisters n tail).map Op.core) (store.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem && true = true
      simpa using granted slot List.mem_cons_self
    · intro next member
      have stack : (store.step s).reg 2#5 = s.reg 2#5 := rfl
      rw [stack]
      have permit := store.permissions s
      let addr := s.reg 2#5 + BitVec.ofNat 64 (n + 8 * next.2)
      have eq := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm permit (fun p => p.w && !p.x) addr 8
      unfold Access.permitted Arm64.Memory.canWrite
      change ((addr.toNat % 8 == 0) && (store.step s).mem.allPerm (fun p => p.w && !p.x) addr 8) = true
      rw [eq]
      exact granted next (List.mem_cons_of_mem _ member)

private theorem save_grants {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    ∀ i : Fin 13, (Access.write (locals s + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted s.mem = true := by
  intro i
  have address : locals s + BitVec.ofNat 64 (64 + 8 * i.val) =
      (stackArea s).base + BitVec.ofNat 64 (320 + 8 * i.val) := by
    have first : (stackArea s).base + 256#64 = locals s := by
      change s.reg 2#5 - 432#64 + 256#64 = s.reg 2#5 - 176#64
      rw [show (432#64 : Addr) = 176#64 + 256#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [← first, BitVec.add_assoc]
    change (stackArea s).base + (BitVec.ofNat 64 256 + BitVec.ofNat 64 (64 + 8 * i.val)) = _
    rw [← BitVec.ofNat_add, ← Nat.add_assoc]
  have writable := caller_region_write s.mem _ c.stack_valid c.stackWrite (320 + 8 * i.val) 8
    (by change 320 + 8 * i.val + 8 ≤ 432; have := i.isLt; omega)
  have alignment : (locals s + BitVec.ofNat 64 (64 + 8 * i.val)).toNat % 8 = 0 := by
    have aligned := locals_aligned c
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [address] at alignment
  simp only [Access.permitted, Width.bytes, address, alignment, beq_self_eq_true, Bool.true_and, writable]

private theorem entered_data {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    DataGrants (enter ++ logInit) s := by
  have moves : ∀ (u : CPU),
      DataGrants ([move 9 10, move 18 11] ++ logInit) u :=
    fun _ => ⟨rfl, rfl, rfl, rfl, trivial⟩
  rw [enter, List.append_assoc, dataGrants_append]
  refine ⟨?_, moves _⟩
  let reserved := (reserveStack 64).step s
  have stack : reserved.reg 2#5 = locals s := by
    change ((reserveStack 64).step s).reg 2#5 = stackBase 64 s
    rw [reserved_effect]
    change (s.put 2#5 (stackBase 64 s)).reg 2#5 = _
    rw [reg_put]
    rfl
  have memory : reserved.mem = s.mem := by
    change ((reserveStack 64).step s).mem = s.mem
    rw [reserved_effect]
    rfl
  change _ ∧ DataGrants ((saveRegisters 64 saved.zipIdx).map Op.core) reserved
  refine ⟨rfl, frame_stores 64 _ _ ?_⟩
  intro slot member
  rw [stack, memory]
  have bounds : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  exact save_grants c ⟨slot.2, bounds slot member⟩

structure AtLog (s t : CPU) (base : Addr) (order : Nat) : Prop where
  path : LinkedReplay base s (observations (enter ++ logInit) s) t
  pc : t.pc = base + 0x24#64
  frame : t.reg 2#5 = locals s
  counter : t.reg 5#5 = 0#64
  scan : t.reg 6#5 = BitVec.ofNat 64 order
  table : t.reg 9#5 = s.reg 10#5
  orderReg : t.reg 18#5 = BitVec.ofNat 64 order

theorem enter_log {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    AtLog s (logStart s) base order := by
  have path := fragment_replay fragment_starts.1
    (by simpa using c.pc) c.code c.root_fetch (entered_data c)
  refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [entered_log_effect, (entered_frame_matches s).2]
  · have h := Crypto.HMACSHA256.RISCV64.enteredFrame_pc .entry s
    simp [h, c.pc, BitVec.add_assoc]
  · simp (config := {decide := true}) [Crypto.HMACSHA256.RISCV64.enteredFrame_sp, locals]
  · simp (config := {decide := true})
  · simp (config := {decide := true}) [c.input]
  · simp (config := {decide := true})
  · simp (config := {decide := true}) [c.input]

end Crypto.Kzg.RootsOfUnity.RISCV64
