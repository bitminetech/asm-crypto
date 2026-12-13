import Proofs.KzgValidateG1.RISCVPlan
import Proofs.KzgValidateG1.RISCVAdmission

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access memoryEvent MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (validAES)
open Crypto.KzgValidateG1.Image (riscvInstructions)
open Crypto.Keccak256 (DecodedBytes byteLength decodeSequence instructionAt)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)

def siteCheck (offset : Nat) (op : Operation) : Bool :=
  match op with
  | .baseline op => instructionAt (some imageDecode) offset == some (.baseline op) && validAES op
  | .loadUnsignedHalf d r i => offset == 48 && d == 6 && r == 9 && i == 2

private theorem sequence_is_image :
    decodeSequence decodeChunk Operation.width (byteLength riscvInstructions) 0 riscvInstructions = some imageDecode := by
  decide +kernel

theorem siteCheck_at {base : Addr} {offset : Nat} {s : CPU} {op : Operation}
    (checked : siteCheck offset op = true) (pc : s.pc = base + BitVec.ofNat 64 offset) : AtSite base s op := by
  cases op with
  | baseline op =>
    obtain ⟨code, valid⟩ := Bool.and_eq_true_iff.mp checked
    have h := beq_iff_eq.mp code
    rw [← sequence_is_image] at h
    obtain ⟨site⟩ := baseline_site h
    exact .baseline site valid pc
  | loadUnsignedHalf d r i =>
    simp only [siteCheck, Bool.and_eq_true_iff, beq_iff_eq] at checked
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := checked
    exact .halfword pc

def observations : List Operation → CPU → List Event
  | [], _ => []
  | op :: ops, s => op.observe s :: observations ops (op.step s)

@[simp] theorem run_nil (s : CPU) : run [] s = s := rfl

@[simp] theorem run_cons (op : Operation) (ops : List Operation) (s : CPU) :
    run (op :: ops) s = run ops (op.step s) := rfl

theorem run_append (a b : List Operation) (s : CPU) : run (a ++ b) s = run b (run a s) := by
  simp [run, List.foldl_append]

theorem observations_append (a b : List Operation) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons h t ih => simp [observations, ih]

def straightCheck : Nat → List Operation → Bool
  | _, [] => true
  | i, op :: ops => siteCheck i op && (i % 2 == 0) && straightCheck (i + op.width) ops

def follows : List Operation → CPU → Prop
  | [], _ | [_], _ => True
  | op :: h :: tail, s =>
      (op.step s).pc = s.pc + BitVec.ofNat 64 op.width ∧ follows (h :: tail) (op.step s)

theorem Event.allowed_permissions (s t : CPU) (e : Event) (live : e.allowed s.mem)
    (perms : ∀ p, t.mem.perm p = s.mem.perm p)
    (read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) : e.allowed t.mem := by
  cases e with
  | baseline xs =>
    apply List.all_eq_true.mpr
    intro a member
    have original := List.all_eq_true.mp live _ member
    cases a with
    | read addr width =>
      obtain ⟨align, grant⟩ := Bool.and_eq_true_iff.mp original
      exact Bool.and_eq_true_iff.mpr ⟨align, read _ _ grant⟩
    | fetch | write =>
      simpa only [Crypto.RISCV64.Access.permitted, Arm64.Memory.canExec, Arm64.Memory.canRead,
        Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perms] using original
  | halfword pc addr =>
    exact ⟨live.1, read _ _ live.2⟩

theorem block {scope : BorrowScope} {base : Addr} {s : CPU} {i : Nat} {ops : List Operation}
    (code : straightCheck i ops = true) (pc : s.pc = base + BitVec.ofNat 64 i)
    (align : base.toNat % 2 = 0) (linear : follows ops s)
    (rights : ∀ e ∈ observations ops s, e.owned scope)
    (permitted : ∀ e ∈ observations ops s, e.allowed s.mem) :
    Plan base scope s (observations ops s) (run ops s) := by
  induction ops generalizing i s with
  | nil => exact .nil _
  | cons op ops ih =>
    have both := Bool.and_eq_true_iff.mp code
    obtain ⟨head, even⟩ := Bool.and_eq_true_iff.mp both.1
    have aligned : s.pc.toNat % 2 = 0 := by
      have evenNat := beq_iff_eq.mp even
      rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine Plan.cons (siteCheck_at head pc) aligned (rights _ List.mem_cons_self)
      (permitted _ List.mem_cons_self) ?_
    cases ops with
    | nil => exact .nil _
    | cons h t =>
      have atNext : (op.step s).pc = base + BitVec.ofNat 64 (i + op.width) := by
        rw [linear.1, pc, BitVec.add_assoc, BitVec.ofNat_add]
      apply ih both.2 atNext linear.2 (fun e member => rights e (List.mem_cons_of_mem _ member))
      intro e member
      apply Event.allowed_permissions s (op.step s) e
        (permitted e (List.mem_cons_of_mem _ member)) (op.permission s)
      cases op with
      | baseline op => exact op.keeps_read s
      | loadUnsignedHalf => exact fun _ _ h => h

theorem Plan.perm {scope : BorrowScope} {base : Addr} {s t : CPU} {es : List Event}
    (plan : Plan base scope s es t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction plan with
  | nil => rfl
  | @cons s _ op _ _ _ _ _ _ ih => exact ih.trans (op.permission s p)

theorem Plan.frame {scope : BorrowScope} {base : Addr} {s t : CPU} {es : List Event}
    (plan : Plan base scope s es t) (p : Addr) (forbid : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction plan with
  | nil => rfl
  | @cons s _ op _ _ _ owned _ _ ih =>
    exact ih.trans (op.frame s p (fun a mem wrote => forbid ((owned a mem).2.1 p wrote)))

theorem Plan.owned {scope : BorrowScope} {base : Addr} {s t : CPU} {es : List Event}
    (plan : Plan base scope s es t) (e : Event) (member : e ∈ es) : e.owned scope := by
  induction plan with
  | nil => cases member
  | cons _ _ owns _ _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact owns
    · exact ih later

theorem Resources.scheduleCode {base : Addr} {s t : CPU} (r : Resources base s)
    {env : MemorySchedule (scopeAt base s).protected}
    (same : ∀ p, (wrapperArea base).Contains p → t.mem.cells p = s.mem.cells p) :
    ScheduledCode env riscvInstructions base t := by
  have hit j (hj : j < byteLength riscvInstructions + 2) :=
    caller_region_contains_offset (wrapperArea base) r.placement.window.noWrap j hj
  exact BlsKeyValidatePoint.RISCV64.code_across_cells r.wrapper r.placement
    (fun j hj => .inl (.inl (.inl (hit j hj)))) (fun j hj => same _ (hit j hj))

#print axioms block

end Crypto.KzgValidateG1.RISCV64
