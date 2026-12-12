import Proofs.KzgRootsOfUnity.Qualified.RISCVRegions
import Proofs.KzgFrPow.RISCVFrame

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (caller_region_write caller_region_read caller_region_contains_offset
  caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrPow.RISCV64
  (allocation frame stackBase reserveStack reserved_effect saveRegisters saved framed)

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
    ∀ i : Fin 13, (Access.write (locals s + BitVec.ofNat 64 (80 + 8 * i.val)) .double).permitted s.mem = true := by
  intro i
  have address : locals s + BitVec.ofNat 64 (80 + 8 * i.val) =
      (stackArea s).base + BitVec.ofNat 64 (368 + 8 * i.val) := by
    have first : (stackArea s).base + 288#64 = locals s := by
      change s.reg 2#5 - 480#64 + 288#64 = s.reg 2#5 - 192#64
      rw [show (480#64 : Addr) = 192#64 + 288#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [← first, BitVec.add_assoc]
    change (stackArea s).base + (BitVec.ofNat 64 288 + BitVec.ofNat 64 (80 + 8 * i.val)) = _
    rw [← BitVec.ofNat_add, ← Nat.add_assoc]
  have writable := caller_region_write s.mem _ c.stack_valid c.stackWrite (368 + 8 * i.val) 8
    (by change 368 + 8 * i.val + 8 ≤ 480; have := i.isLt; omega)
  have alignment : (locals s + BitVec.ofNat 64 (80 + 8 * i.val)).toNat % 8 = 0 := by
    have aligned := locals_aligned c
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [address] at alignment
  simp only [Access.permitted, Width.bytes, address, alignment, beq_self_eq_true, Bool.true_and, writable]

theorem frame_data {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    DataGrants ((frame 80).map Op.core) s := by
  let reserved := (reserveStack 80).step s
  have stack : reserved.reg 2#5 = locals s := by
    change ((reserveStack 80).step s).reg 2#5 = stackBase 80 s
    rw [reserved_effect]
    change (s.put 2#5 (stackBase 80 s)).reg 2#5 = _
    rw [reg_put]
    rfl
  have memory : reserved.mem = s.mem := by
    change ((reserveStack 80).step s).mem = s.mem
    rw [reserved_effect]
    rfl
  change _ ∧ DataGrants ((saveRegisters 80 saved.zipIdx).map Op.core) reserved
  refine ⟨rfl, frame_stores 80 _ _ ?_⟩
  intro slot member
  rw [stack, memory]
  have bounds : ∀ slot ∈ saved.zipIdx, slot.2 < 13 := by decide +kernel
  exact save_grants c ⟨slot.2, bounds slot member⟩


private theorem frame_pc_regs (s : CPU) :
    (framed 80 s).pc = s.pc + 28#64 ∧ (framed 80 s).reg 2#5 = locals s ∧
      (framed 80 s).reg 10#5 = s.reg 10#5 ∧ (framed 80 s).reg 11#5 = s.reg 11#5 := by
  dsimp only [framed]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (s.put 2#5 (locals s)).reg 2#5 = _
    simp [reg_put]
  · change (s.put 2#5 (locals s)).reg 10#5 = _
    simp [reg_put]
  · change (s.put 2#5 (locals s)).reg 11#5 = _
    simp [reg_put]

private theorem frame_outside {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order)
    (p : Addr) (outside : ¬(stackArea s).Contains p) : (framed 80 s).mem.cells p = s.mem.cells p := by
  let lowered := s.put 2#5 (locals s)
  have loweredSP : lowered.reg 2#5 = locals s := by simp [lowered, reg_put]
  change (Crypto.Kzg.FrPow.RISCV64.savedMemory 80 lowered saved.zipIdx).cells p = lowered.mem.cells p
  have areaBase : (stackArea s).base + 288#64 = locals s := by
    change s.reg 2#5 - 480#64 + 288#64 = s.reg 2#5 - 192#64
    rw [show (480#64 : Addr) = 192#64 + 288#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have distance (slot : Reg × Nat) (bounds : slot.2 < 13) :
      8 ≤ (p - (lowered.reg 2#5 + BitVec.ofNat 64 (80 + 8 * slot.2))).toNat := by
    let off := 368 + 8 * slot.2
    let r := regionSlice (stackArea s) off 8
    have fit : off + 8 ≤ (stackArea s).bytes := by change off + 8 ≤ 480; dsimp [off]; omega
    have address : lowered.reg 2#5 + BitVec.ofNat 64 (80 + 8 * slot.2) = r.base := by
      rw [loweredSP, ← areaBase, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
      rfl
    rw [address]
    exact caller_outside_delta r (regionSlice_valid _ _ _ c.stack_valid fit) p
      (fun h => outside (regionSlice_inside _ _ _ c.stack_valid fit p h))
  have cells (slots : List (Reg × Nat)) (bounds : ∀ slot ∈ slots, slot.2 < 13) (m : Arm64.Memory) :
      (slots.foldl (fun memory (r, i) => memory.write64
        (lowered.reg 2#5 + BitVec.ofNat 64 (80 + 8 * i)) (lowered.reg r)) m).cells p = m.cells p := by
    induction slots generalizing m with
    | nil => rfl
    | cons slot rest ih =>
      rw [List.foldl_cons, ih (fun k h => bounds k (List.mem_cons_of_mem _ h))]
      exact write64_cells_outside _ _ _ _ (distance slot (bounds slot List.mem_cons_self))
  exact cells _ (by decide +kernel) _

private theorem frame_check : checkFragment Routine.roots 0 ((frame 80).map Op.core) = true := by decide +kernel

private theorem frame_run (s : CPU) : runCode ((frame 80).map Op.core) s = framed 80 s := by
  have lift (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
      runCode (ops.map Op.core) u = Crypto.Kzg.FrPow.RISCV64.run ops u := by
    induction ops generalizing u with
    | nil => rfl
    | cons op tail ih => exact ih (op.step u)
  rw [lift, Crypto.Kzg.FrPow.RISCV64.frame_effect]

structure AtLog (s t : CPU) (base : Addr) (order : Nat) : Prop where
  path : LinkedReplay base s (observations (enter ++ logInit) s) t
  pc : t.pc = base + 0x26#64
  frame : t.reg 2#5 = locals s
  counter : t.reg 5#5 = 0#64
  scan : t.reg 6#5 = BitVec.ofNat 64 order
  table : t.reg 9#5 = s.reg 11#5
  orderReg : t.reg 18#5 = BitVec.ofNat 64 order
  memory : t.mem = (framed 80 s).mem

theorem enter_log {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    AtLog s (logStart s) base order := by
  have code := frame_data c
  have savedPath := fragment_replay frame_check (by simpa using c.pc) c.code c.root_fetch code
  rw [frame_run] at savedPath
  have ⟨pc, sp, input, output⟩ := frame_pc_regs s
  have member : orderArea s ∈ constants base s := by simp [constants]
  have space := c.poolValid _ member
  have readable : s.mem.canRead (s.reg 10#5) 8 = true := by
    simpa [orderArea] using caller_region_read _ _ space (c.poolRead _ member) 0 8 (by change 0 + 8 ≤ 8; decide)
  have beforeRead := savedPath.keeps_readable (s.reg 10#5) 8 readable
  have stable : (framed 80 s).mem.read64 (s.reg 10#5) = BitVec.ofNat 64 order := by
    rw [← c.input]
    apply read64_eq_of_cells
    intro i
    have inside := caller_region_contains_offset _ space i.val i.isLt
    exact frame_outside c _ (fun h => c.stackPool _ member _ ⟨h, inside⟩)
  have args : DataGrants ([move 9 11, scalar (.load .double 18 10 0) 4] ++ logInit) (framed 80 s) := by
    refine ⟨rfl, ?_, rfl, rfl, trivial⟩
    have zero : (framed 80 s).reg 0#5 = 0#64 := reg_zero _
    have moved : (move 9 11).step (framed 80 s) = ((framed 80 s).put 9 ((framed 80 s).reg 11)).advance 2 := by
      simp [move, scalar, Op.step, Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]
      rfl
    rw [moved]
    change ((Access.read ((((framed 80 s).put 9 ((framed 80 s).reg 11)).advance 2).reg 10#5 + 0#64) .double).permitted (framed 80 s).mem && true) = true
    have arg : (((framed 80 s).put 9 ((framed 80 s).reg 11)).advance 2).reg 10#5 = s.reg 10#5 := by
      change ((framed 80 s).put 9 ((framed 80 s).reg 11)).reg 10#5 = _
      simpa [reg_put] using input
    rw [arg, BitVec.add_zero]
    simp [Access.permitted, Width.bytes, c.inputAlign, beforeRead]
  have data : DataGrants (enter ++ logInit) s := by
    rw [enter, List.append_assoc, dataGrants_append, frame_run]
    exact ⟨code, args⟩
  have path := fragment_replay fragment_starts.1 (by simpa using c.pc) c.code c.root_fetch data
  have atOrder : (framed 80 s).mem.read64 (s.reg 10) = BitVec.ofNat 64 order := stable
  refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [entered_log_effect]
  all_goals dsimp only
  all_goals rw [atOrder]
  · simp [CPU.advance, CPU.put, pc, c.pc, BitVec.add_assoc]
  · change (((((framed 80 s).put 9 (s.reg 11)).put 18 (BitVec.ofNat 64 order)).put 5 0#64).put
      6 (BitVec.ofNat 64 order)).reg 2#5 = _
    simpa [reg_put] using sp
  · change (((((framed 80 s).put 9 (s.reg 11)).put 18 (BitVec.ofNat 64 order)).put 5 0#64).put
      6 (BitVec.ofNat 64 order)).reg 5#5 = _
    simp [reg_put]
  · change (((((framed 80 s).put 9 (s.reg 11)).put 18 (BitVec.ofNat 64 order)).put 5 0#64).put
      6 (BitVec.ofNat 64 order)).reg 6#5 = _
    simp [reg_put]
  · change (((((framed 80 s).put 9 (s.reg 11)).put 18 (BitVec.ofNat 64 order)).put 5 0#64).put
      6 (BitVec.ofNat 64 order)).reg 9#5 = _
    simp [reg_put]
  · change (((((framed 80 s).put 9 (s.reg 11)).put 18 (BitVec.ofNat 64 order)).put 5 0#64).put
      6 (BitVec.ofNat 64 order)).reg 18#5 = _
    simp [reg_put]
  · rfl

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
