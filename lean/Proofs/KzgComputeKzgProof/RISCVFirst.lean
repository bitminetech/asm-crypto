import Proofs.KzgComputeKzgProof.RISCVInitial
set_option autoImplicit false

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access memoryEvent)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_write allPerm_true_iff caller_region_contains_offset)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations execute dataGrants_append)
open Crypto.Kzg.FrInverse.RISCV64 (saveRegisters stackBase reserveStack reserved_effect)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

open Crypto.RISCV64.Linked (Loaded)
open Crypto.Kzg.FrInverse.RISCV64 (frame_effect framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_reg)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)
open Crypto.ARM64.Imported (caller_region_read)
theorem Invocation.parent_loaded {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n) : Loaded (images base) s.mem := by
  constructor
  · intro _
    exact c.image.wrapper
  · intro site j inside
    cases site
    change j < Crypto.Keccak256.byteLength riscvInstructions at inside
    change (((s.mem.perm (base + BitVec.ofNat 64 j)).w &&
      !(s.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
    have exec := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp c.image.executable j (by
      change j < Crypto.Keccak256.byteLength riscvInstructions + 2; omega)
    change (s.mem.perm (base + BitVec.ofNat 64 j)).x = true at exec
    simp [exec]

theorem Invocation.wrapper_exec {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n) : CodeGrants riscvInstructions base s := by
  refine ⟨c.image.align, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fit
  exact (allPerm_true_iff _ _ _ _).mp c.image.executable i (by change i < byteLength riscvInstructions + 2; omega)

theorem Invocation.wrapper_fetch {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n)
    (off count : Nat) (fits : off + count ≤ byteLength riscvInstructions) :
    CallAccess (scope rom base s n) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) count)) := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  rintro p ⟨j, inside, rfl⟩
  change j < count at inside
  change (scope rom base s n).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl (.inr (.inr (.inr ⟨codeRegion base,.inl rfl,caller_region_contains_offset _ (c.mapping.constantsValid _ (.inl rfl)) _ (by
    change off + j < byteLength riscvInstructions + 2
    omega)⟩)))


def saves (s : CPU) := localFrame s
theorem saves_base (s : CPU) : (saves s).base = s.reg 2#5 - 112#64 := rfl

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


theorem Invocation.save_word {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n) (i : Fin 13) :
    (Access.write (stackBase 0 s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true := by
  have valid := c.local_valid
  have inside := c.local_inside
  have stack : stackBase 0 s = (saves s).base := (saves_base s).symm
  have granted := caller_region_write s.mem _ valid (fun p h => c.writable p (.inl (inside p h))) (8 * i.val) 8
    (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
  change s.mem.canWrite ((saves s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true at granted
  rw [← stack] at granted
  have aligned : (stackBase 0 s + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0 := by
    have room := c.enough
    have start := c.stackAlign
    change (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat; omega),
      BitVec.toNat_ofNat]
    change ((s.reg 2#5).toNat - 112 + 8 * i.val % 2 ^ 64) % 2 ^ 64 % 8 = 0
    omega
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and, granted]

theorem Invocation.enter_grants {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n) :
    DataGrants enterFragment s := by
  let restCode : List Op := ((enterCode ++ [capacityBranch]).drop (Crypto.Kzg.FrInverse.RISCV64.frame 0).length).filterMap projectWrapper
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
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
    have arg : (framed 0 s).reg 13#5 = s.reg 13#5 := by
      rw [(entered_frame_matches s).1];exact enteredFrame_reg _ _ _ (by decide)
    have read : (framed 0 s).mem.canRead (s.reg 13#5) 8 = true := by
      have h := caller_region_read (framed 0 s).mem _ c.header_valid (fun p v => by
        have hit := c.mapping.header_inside p v
        have cell := c.outside (p := p) (fun st => c.mapping.stackStorage p ⟨st,hit⟩)
        rw [Crypto.ARM64.Imported.canRead_cells_eq _ s.mem _ _ (by
          intro i hi
          have z : i = 0 := by omega
          simpa [z] using cell)]
        exact c.readable p (.inr (.inr (.inl hit)))) 0 8 (by exact Nat.le_refl 8)
      simpa [buffers,Buffers.header] using h
    have aligned : (s.reg 13#5).toNat % 8 = 0 := c.mapping.aligned
    have zero : (framed 0 s).reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero _
    simp (config := {decide := true}) [scalar,Op.step,Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
      Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,Crypto.RISCV64.pc_advance,Crypto.RISCV64.pc_put,
      Crypto.RISCV64.reg_zero,arg,zero,Access.permitted,Crypto.RISCV64.Width.bytes,aligned,read]
    all_goals try simp [CPU.advance,CPU.put,read]

theorem Invocation.first {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n) :
    Replay (images base) s (observations enterFragment s) (runCode (enterCode ++ [capacityBranch]) s) := by
  have steps : execute enterFragment s = runCode (enterCode ++ [capacityBranch]) s := by rw [lifted_execute,enter_lift]
  rw [← steps]
  have pc : s.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay (r := ()) (enter_checked base) pc c.parent_loaded c.wrapper_exec c.enter_grants

theorem Invocation.wrapper_save {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n)
    (store : Bool) (i : Nat) (fits : i < 13) :
    CallAccess (scope rom base s n) (memoryEvent
      (if store then .write ((s.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * i)) .double
       else .read ((s.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * i)) .double)) := by
  have inside j (h : j < 8) : (frame s).Contains
      (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
    have valid := c.local_valid
    rw [← saves_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.local_inside _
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

theorem Invocation.wrapper_spill {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n)
    (store : Bool) (slots : List FrameSlot) (off : Nat)
    (fits : off + 2 * slots.length ≤ byteLength riscvInstructions)
    (valid : ∀ slot ∈ slots, slot.index < 13) :
    ∀ e ∈ spillEvents .key store (s.reg 2#5 - 112#64) (base + BitVec.ofNat 64 off) slots,
      ∀ a ∈ e, CallAccess (scope rom base s n) (memoryEvent a) := by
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
      [[.fetch (s.pc + 28#64) 2], [.fetch (s.pc + 30#64) 2], [.fetch (s.pc + 32#64) 2],
       [.fetch (s.pc + 34#64) 2], [.fetch (s.pc + 36#64) 2], [.fetch (s.pc + 38#64) 2], [.fetch (s.pc + 40#64) 4], [.fetch (s.pc + 44#64) 4,.read (s.reg 13#5) .double], [.fetch (s.pc + 48#64) 4]] := by
  have append (a b : List Op) (u : CPU) :
      observations (a ++ b) u = observations a u ++ observations b (execute a u) := by
    induction a generalizing u with
    | nil => rfl
    | cons op rest ih => simp only [observations, execute, List.cons_append, List.foldl_cons, ih]
  let tail : List Op := ((enterCode ++ [capacityBranch]).drop (Crypto.Kzg.FrInverse.RISCV64.frame 0).length).filterMap projectWrapper
  have split : enterFragment = Crypto.Kzg.FrInverse.RISCV64.frame 0 ++ tail := by decide +kernel
  rw [split, append, (entered_frame_observations s).1]
  change _ ++ observations tail (Crypto.Kzg.FrInverse.RISCV64.run (Crypto.Kzg.FrInverse.RISCV64.frame 0) s) = _
  rw [frame_effect]
  have pc : (framed 0 s).pc = s.pc + 28#64 := by rw [(entered_frame_matches s).1, enteredFrame_pc]
  have arg : (framed 0 s).reg 13#5 = s.reg 13#5 := by
    rw [(entered_frame_matches s).1];exact enteredFrame_reg _ _ _ (by decide)
  have zero : (framed 0 s).reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero _
  have tailEq : tail = [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,scalar (.add 20 0 13) 2,
      scalar (.add 21 0 14) 2,scalar (.add 22 0 15) 2,
      .core (.core (.core (.core (.lui 5 2097152)))),scalar (.load .double 6 20 0) 4,
      scalar (.branch .ltu 6 5 118) 4] := by decide +kernel
  rw [tailEq]
  simp (config := {decide := true}) [observations,scalar,Op.step,Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
      Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,Crypto.RISCV64.pc_advance,Crypto.RISCV64.pc_put,
      Crypto.RISCV64.reg_zero,arg,pc,zero,BitVec.add_assoc]
  all_goals rfl

theorem Invocation.first_access {rom : Crypto.Baseline.Region → Prop} {base : Addr} {s : CPU} {n : Nat} (c : Invocation rom base s n) :
    ∀ e ∈ observations enterFragment s, ∀ a ∈ e, CallAccess (scope rom base s n) (memoryEvent a) := by
  rw [first_trace, c.pc]
  intro e member a hit
  rw [List.mem_append] at member
  rcases member with early | tail
  · rcases List.mem_cons.mp early with rfl | spill
    · obtain rfl := List.mem_singleton.mp hit
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using c.wrapper_fetch 0 2 (by decide +kernel)
    · exact c.wrapper_spill true frameSlots 2 (by decide +kernel) (by decide +kernel) e spill a hit
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hit <;> try subst a
    · exact c.wrapper_fetch 28 2 (by decide +kernel)
    · exact c.wrapper_fetch 30 2 (by decide +kernel)
    · exact c.wrapper_fetch 32 2 (by decide +kernel)
    · exact c.wrapper_fetch 34 2 (by decide +kernel)
    · exact c.wrapper_fetch 36 2 (by decide +kernel)
    · exact c.wrapper_fetch 38 2 (by decide +kernel)
    · exact c.wrapper_fetch 40 4 (by decide +kernel)
    · rcases hit with rfl | rfl
      · exact c.wrapper_fetch 44 4 (by decide +kernel)
      · refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
        rintro p ⟨j,hj,rfl⟩
        exact .inr (.inr (.inl (c.mapping.header_inside _
          (caller_region_contains_offset _ c.header_valid j hj))))
    · exact c.wrapper_fetch 48 4 (by decide +kernel)

end Crypto.Kzg.ComputeKzgProof.RISCV64
