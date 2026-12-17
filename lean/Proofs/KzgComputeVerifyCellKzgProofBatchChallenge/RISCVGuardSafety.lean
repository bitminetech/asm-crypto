import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHeaderAccess
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Access memoryEvent)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restricted_read8 restricted_exec)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_read caller_region_write)

open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.Kzg.FrInverse.RISCV64 (saveRegisters stackBase reserveStack reserved_effect frame_effect)
open Crypto.X25519.Invert.RISCV64 (dataGrants_append)

namespace GuardTrace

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
    let store := Crypto.X25519.Invert.RISCV64.scalar (.store .double slot.1 2 (BitVec.ofNat 64 (n + 8 * slot.2))) 2
    change ((store.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (saveRegisters n tail) (store.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2#5 + BitVec.ofNat 64 (n + 8 * slot.2)) .double).permitted s.mem && true = true
      simpa using granted slot List.mem_cons_self
    · intro next member
      have stack : (store.step s).reg 2#5 = s.reg 2#5 := rfl
      rw [stack]
      exact access_after store s _ (granted next (List.mem_cons_of_mem _ member))


private theorem save_word (c : EntryData s b q fixed) (h : AccessRights b (stack s) fixed s) (i : Fin 13) :
    (Access.write (stackBase 0 s + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true := by
  have valid := c.spill_valid
  have inside := c.spill_inside
  have stack : stackBase 0 s = (spill s).base := rfl
  have granted := caller_region_write s.mem _ valid (fun p hit => h.write p (.inl (inside p hit))) (8 * i.val) 8
    (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
  change s.mem.canWrite ((spill s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true at granted
  rw [← stack] at granted
  have aligned : (stackBase 0 s + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0 := by
    have room := c.enough
    have start := c.aligned
    change (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (by change 112 ≤ (s.reg 2#5).toNat; omega),
      BitVec.toNat_ofNat]
    change ((s.reg 2#5).toNat - 112 + 8 * i.val % 2 ^ 64) % 2 ^ 64 % 8 = 0
    omega
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, beq_self_eq_true, Bool.true_and, granted]


theorem data (a : EntryData s b q fixed) (h : AccessRights b (stack s) fixed s) :
    DataGrants Block.entry.code s := by
  rw [Block.code,entry_split,dataGrants_append]
  refine ⟨?_,?_⟩
  · let t := (reserveStack 0).step s
    have stack : t.reg 2#5 = stackBase 0 s := by
      unfold t
      rw [reserved_effect]
      change (s.put 2#5 (stackBase 0 s)).reg 2#5 = _
      rw [Crypto.RISCV64.reg_put]
      rfl
    have mem : t.mem = s.mem := by unfold t; rw [reserved_effect]; rfl
    have bounds : ∀ slot ∈ Crypto.Kzg.FrInverse.RISCV64.saved.zipIdx, slot.2 < 13 := by decide +kernel
    refine ⟨rfl, save_data 0 Crypto.Kzg.FrInverse.RISCV64.saved.zipIdx t ?_⟩
    intro slot present
    rw [stack, mem]
    simpa only [Nat.zero_add] using save_word a h ⟨slot.2, bounds slot present⟩

  · change DataGrants (capture ++ (enter.drop 24 ++ capacity)) (run (Crypto.Kzg.FrInverse.RISCV64.frame 0) s)
    rw [frame_effect,enter_bytes,capacity_bytes]
    have read {r : Region} (valid : r.Valid) (away : (stack s).Disjoint r)
        (held : ∀ p, r.Contains p → (ownership b (stack s) fixed).protected p)
        (i : Nat) (fit : i + 8 ≤ r.bytes) :
        (saved s).mem.canRead (r.base + BitVec.ofNat 64 i) 8 = true := by
      apply caller_region_read _ _ valid _ _ _ fit
      intro p hit
      have same := saved_away a.spill_valid (a.spill_apart away) p hit
      rw [Crypto.ARM64.Imported.canRead_cells_eq _ s.mem _ _ (by
        intro i hi
        have z : i = 0 := by omega
        simpa [z] using same)]
      exact h.read p (held p hit)
    have count {l : ListBuffer} {w n : Nat} (v : l.Valid w n) (member : l.region ∈ b.shared) :
        (Access.read (l.region.base + 16#64) .double).permitted (saved s).mem = true := by
      have ok := read v.extent (a.regions.stackInput _ member)
        (fun _ hit => .inl (.inl ⟨_,member,hit⟩)) 16 (by have := v.room;have := v.header;omega)
      have align : (l.region.base + 16#64).toNat % 8 = 0 := by
        rw [BitVec.toNat_add]
        change (l.region.base.toNat + 16) % 2^64 % 8 = 0
        have := v.aligned
        omega
      simp only [Access.permitted,Crypto.RISCV64.Width.bytes,align,beq_self_eq_true,Bool.true_and]
      exact ok
    have space : (Access.read b.scratch.base .double).permitted (saved s).mem = true := by
      simp only [Access.permitted,Crypto.RISCV64.Width.bytes,a.regions.scratchAligned,
        beq_self_eq_true,Bool.true_and]
      simpa using read a.regions.scratch a.regions.stackStorage
        (fun _ hit => .inr (.inr (.inl hit))) 0 a.regions.header
    have args := a.arguments
    change DataGrants (capture ++ (enterOps.drop 24 ++ capacityOps)) (saved s)
    have one := count a.regions.commitments (by simp [Buffers.shared])
    have two := count a.regions.commitmentIndices (by simp [Buffers.shared])
    have m := args.commitments
    have n := args.commitmentIndices
    have w := args.dest
    clear args
    generalize saved s = u at one two space m n w ⊢
    have put_mem (t : CPU) (r : Reg) (v : Addr) : (t.put r v).mem = t.mem := rfl
    have advance_mem (t : CPU) (n : Nat) : (t.advance n).mem = t.mem := rfl
    simp (config := {decide := true}) [DataGrants,capture,enterOps,capacityOps,
      Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      show u.reg 0#5 = 0#64 from reg_zero u,m,n,w,one,two,space]

theorem verified (ctx : IndexMark.Context base b (stack s) fixed s)
    (a : EntryData s b q fixed) (pos : Located base .entry s) :
    ctx.Checked (Block.entry.trace s) (afterGuard s) := by
  let sc := ownership b (stack s) fixed
  let small := view sc s
  have exec : CodeGrants riscvInstructions base small :=
    ⟨ctx.exec.align,(restricted_exec (scope := sc) (m := s.mem)
      (fun i hi => ctx.held i (by omega))).trans ctx.exec.executable⟩
  have rom : Loaded (images base) small.mem := by
    constructor
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 sc s.mem _)).trans (ctx.code.bytes r i hi)
    · intro r i hi
      have p := (allPerm_true_iff _ _ _ _).mp exec.executable i hi
      change (small.mem.perm (base + BitVec.ofNat 64 i)).x = true at p
      change ((_ && !(small.mem.perm (base + BitVec.ofNat 64 i)).x) = false)
      rw [p];simp

  have path := Block.entry.replay (s := small) (base := base) pos rom exec (data a.clipped ctx.rights.clipped)
  refine ctx.block pos (data a ctx.rights) ?_
  rw [trace_same a a.clipped rfl rfl]
  exact path.borrowed_accesses (restricted_scope sc s.mem)

#print axioms verified
end GuardTrace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
