import Proofs.KzgCosetFft.RISCVFragments
import Proofs.KzgFrInverse.RISCVFrame

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace Crypto.Kzg.CosetFft.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access memoryEvent)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_write allPerm_true_iff caller_region_contains_offset)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations execute dataGrants_append)
open Crypto.Kzg.FrInverse.RISCV64 (frame saveRegisters stackBase reserveStack reserved_effect)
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
  have fits : 256 + 112 ≤ (frame s).bytes := by change 368 ≤ 368; decide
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


open Crypto.ARM64.Imported (caller_region_read caller_outside_delta)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches frame_effect)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_outside enteredFrame_reg)

theorem Invocation.outside {base : Addr} {s : CPU} (c : Invocation base s) {p : Addr}
    (away : ¬(frame s).Contains p) : (framed 0 s).mem.cells p = s.mem.cells p := by
  have fit : 256 + 112 ≤ (frame s).bytes := by change 368 ≤ 368;decide
  have h := caller_outside_delta _ (regionSlice_valid _ _ _ c.frame_valid fit) p
    (fun hit => away (regionSlice_inside _ _ _ c.frame_valid fit _ hit))
  rw [show Crypto.HMACSHA256.regionSlice (frame s) 256 112 = saves s from rfl,saves_base] at h
  rw [(entered_frame_matches s).1]
  apply enteredFrame_outside
  simpa [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset] using Nat.le_trans (by decide : 104 ≤ 112) h

theorem Invocation.flag_value {base : Addr} {s : CPU} (c : Invocation base s) :
    (framed 0 s).mem.read64 (s.reg 13#5) = if backward s then 1#64 else 0#64 := by
  refine Eq.trans ?_ c.inputs.direction
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  exact c.outside (fun hit => c.stackFixed _ hit (.inr (.inr (.inr ⟨_,flag_listed,
    caller_region_contains_offset _ c.valid.mode j.val j.isLt⟩))))

theorem framed_flag (s : CPU) : (framed 0 s).reg 13#5 = s.reg 13#5 := by
  rw [(entered_frame_matches s).1]
  exact enteredFrame_reg .key s _ (by decide)


def moved (t : CPU) :=
  (scalar (.add 20 0 13) 2).step ((scalar (.add 19 0 12) 2).step
    ((scalar (.add 18 0 11) 2).step ((scalar (.add 9 0 10) 2).step t)))

theorem moved_arg (s : CPU) : (moved s).reg 13#5 = s.reg 13#5 := by
  simp (config := {decide := true}) [moved,scalar,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance]

theorem Invocation.enter_grants {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants enterFragment s := by
  let restCode : List Op := (enterCode.drop (Crypto.Kzg.FrInverse.RISCV64.frame 0).length ++ [branch]).filterMap projectWrapper
  have split : enterFragment = Crypto.Kzg.FrInverse.RISCV64.frame 0 ++ restCode := by decide +kernel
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
    have bounds : ∀ slot ∈ Crypto.Kzg.FrInverse.RISCV64.saved.zipIdx, slot.2 < 13 := by decide +kernel
    refine ⟨rfl, save_data _ _ _ ?_⟩
    intro slot present
    rw [stack, mem]
    simpa only [Nat.zero_add] using c.save_word ⟨slot.2, bounds slot present⟩
  · change DataGrants restCode (Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.frame 0) s)
    rw [frame_effect]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, trivial⟩
    have grant := caller_region_read _ _ c.valid.mode (c.poolRead _ flag_listed) 0 8 (by change 0 + 8 ≤ 8; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at grant
    have read : (framed 0 s).mem.canRead (s.reg 13#5) 8 = true := by
      rw [Crypto.ARM64.Imported.canRead_cells_eq _ s.mem _ _ (by
        intro j hj
        exact c.outside (fun hit => c.stackFixed _ hit (.inr (.inr (.inr ⟨_,flag_listed,
          caller_region_contains_offset _ c.valid.mode j hj⟩)))))]
      exact grant
    have aligned : (s.reg 13#5).toNat % 8 = 0 := c.aligned.2.2.2
    change ((Access.read ((moved (framed 0 s)).reg 13#5 + 0#64) .double).permitted (framed 0 s).mem && true) = true
    simp [Access.permitted, Crypto.RISCV64.Width.bytes,moved_arg,framed_flag,aligned,read]

theorem Invocation.wrapper_exec {base : Addr} {s : CPU} (c : Invocation base s) : CodeGrants riscvInstructions base s := by
  refine ⟨c.wrapperAlign, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fit
  exact (allPerm_true_iff _ _ _ _).mp c.wrapperExec i (by change i < byteLength riscvInstructions + 2; omega)

theorem Invocation.first {base : Addr} {s : CPU} (c : Invocation base s) :
    Replay (images base) s (observations enterFragment s) (dispatched s (backward s)) := by
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have path := fragment_replay (r := ()) (enter_checked base) pc c.parent_loaded c.wrapper_exec c.enter_grants
  rw [lifted_execute,enter_lift,dispatch_effect s _ c.flag_value] at path
  exact path

theorem Invocation.wrapper_fetch {base : Addr} {s : CPU} (c : Invocation base s)
    (off count : Nat) (fits : off + count ≤ byteLength riscvInstructions) :
    CallAccess (scope base s) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) count)) := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  rintro p ⟨j, inside, rfl⟩
  change j < count at inside
  change (scope base s).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl (.inl (caller_region_contains_offset _ c.codeValid _ (by
    change off + j < byteLength riscvInstructions + 2
    omega)))

theorem Invocation.wrapper_save {base : Addr} {s : CPU} (c : Invocation base s)
    (store : Bool) (i : Nat) (fits : i < 13) :
    CallAccess (scope base s) (memoryEvent
      (if store then .write ((s.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * i)) .double
       else .read ((s.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * i)) .double)) := by
  have inside j (h : j < 8) : (frame s).Contains
      (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
    have fit : 256 + 112 ≤ (frame s).bytes := by change 368 ≤ 368; decide
    have valid := regionSlice_valid _ _ _ c.frame_valid fit
    rw [← saves_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact regionSlice_inside _ _ _ c.frame_valid fit _
      (caller_region_contains_offset _ valid _ (by change 8 * i + j < 112; omega))
  cases store
  · refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
    rintro _ ⟨j, hj, rfl⟩
    exact .inr (.inl (inside j hj))
  · refine ⟨fun _ h => h.elim, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
    rintro _ ⟨j, hj, rfl⟩
    exact .inl (inside j hj)

open Crypto.HMACSHA256.RISCV64 (spillEvents FrameSlot frameSlots prologueEvents enteredFrame_pc)
open Crypto.Kzg.FrInverse.RISCV64 (entered_frame_observations frame_effect framed entered_frame_matches)

theorem Invocation.wrapper_spill {base : Addr} {s : CPU} (c : Invocation base s)
    (store : Bool) (slots : List FrameSlot) (off : Nat)
    (fits : off + 2 * slots.length ≤ byteLength riscvInstructions)
    (valid : ∀ slot ∈ slots, slot.index < 13) :
    ∀ e ∈ spillEvents .key store (s.reg 2#5 - 112#64) (base + BitVec.ofNat 64 off) slots,
      ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a) := by
  induction slots generalizing off with
  | nil => simp [spillEvents]
  | cons slot tail ih =>
    intro e member a hit
    simp only [spillEvents, List.mem_cons] at member
    rcases member with rfl | next
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact c.wrapper_fetch off 2 (by simp only [List.length_cons] at fits; omega)
      · simpa only [show Crypto.HMACSHA256.RISCV64.HmacRoutine.key.savedOffset = 0 from rfl, Nat.zero_add] using c.wrapper_save store slot.index (valid _ List.mem_cons_self)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at next
      exact ih (off + 2) (by simp only [List.length_cons] at fits; omega)
        (fun i hi => valid i (List.mem_cons_of_mem _ hi)) _ next _ hit

theorem first_trace (s : CPU) : observations enterFragment s =
    prologueEvents .key s.pc (s.reg 2#5) ++
      [[.fetch (s.pc + 28#64) 2], [.fetch (s.pc + 30#64) 2], [.fetch (s.pc + 32#64) 2], [.fetch (s.pc + 34#64) 2],
       [.fetch (s.pc + 36#64) 4, .read (s.reg 13#5) .double], [.fetch (s.pc + 40#64) 4]] := by
  have append (a b : List Op) (u : CPU) :
      observations (a ++ b) u = observations a u ++ observations b (execute a u) := by
    induction a generalizing u with
    | nil => rfl
    | cons op rest ih => simp only [observations, execute, List.cons_append, List.foldl_cons, ih]
  let tail : List Op := (enterCode.drop (Crypto.Kzg.FrInverse.RISCV64.frame 0).length ++ [branch]).filterMap projectWrapper
  have split : enterFragment = Crypto.Kzg.FrInverse.RISCV64.frame 0 ++ tail := by decide +kernel
  rw [split, append, (entered_frame_observations s).1]
  change _ ++ observations tail (Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.frame 0) s) = _
  rw [frame_effect]
  have pc : (framed 0 s).pc = s.pc + 28#64 := by rw [(entered_frame_matches s).1, enteredFrame_pc]
  change _ ++ [[Access.fetch ((framed 0 s).pc) 2],
    [Access.fetch ((framed 0 s).pc + 2#64) 2],
    [Access.fetch ((framed 0 s).pc + 2#64 + 2#64) 2],
    [Access.fetch ((framed 0 s).pc + 2#64 + 2#64 + 2#64) 2],
    [Access.fetch ((framed 0 s).pc + 2#64 + 2#64 + 2#64 + 2#64) 4,
      Access.read ((moved (framed 0 s)).reg 13#5 + 0#64) .double],
    [Access.fetch ((framed 0 s).pc + 2#64 + 2#64 + 2#64 + 2#64 + 4#64) 4]] = _
  rw [pc,moved_arg,framed_flag,BitVec.add_zero]
  simp only [BitVec.add_assoc]
  rfl

theorem Invocation.first_access {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ e ∈ observations enterFragment s, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a) := by
  rw [first_trace, c.pc]
  intro e member a hit
  rw [List.mem_append] at member
  rcases member with early | tail
  · rcases List.mem_cons.mp early with rfl | spill
    · obtain rfl := List.mem_singleton.mp hit
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using c.wrapper_fetch 0 2 (by decide +kernel)
    · exact c.wrapper_spill true frameSlots 2 (by decide +kernel) (by decide +kernel) e spill a hit
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    · subst a;exact c.wrapper_fetch 28 2 (by decide +kernel)
    · subst a;exact c.wrapper_fetch 30 2 (by decide +kernel)
    · subst a;exact c.wrapper_fetch 32 2 (by decide +kernel)
    · subst a;exact c.wrapper_fetch 34 2 (by decide +kernel)
    · rcases hit with rfl | rfl
      · exact c.wrapper_fetch 36 4 (by decide +kernel)
      · refine ⟨?_,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
        rintro _ ⟨j,hj,rfl⟩
        exact .inl (.inr (.inr (.inr ⟨_,flag_listed,caller_region_contains_offset _ c.valid.mode j hj⟩)))
    · subst a;exact c.wrapper_fetch 40 4 (by decide +kernel)

end Crypto.Kzg.CosetFft.RISCV64
