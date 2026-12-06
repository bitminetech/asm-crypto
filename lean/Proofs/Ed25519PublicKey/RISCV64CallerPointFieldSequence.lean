import Proofs.Ed25519PublicKey.RISCV64PointFieldMemory

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def pointFieldExtent : FieldOperation → Nat
  | .add => 170
  | .sub => 202
  | .mul => 660

structure PointFieldLinkage (f : PointOperation) (base : Addr) (s : CPU) : Prop where
  core : CallerText f.code base (pointCoreExtent f) s
  field : ∀ op : FieldOperation,
    CallerText op.image (base + BitVec.ofNat 64 (f.fieldOffset op)) (pointFieldExtent op) s

structure PointBodyMemory (f : PointOperation) (base : Addr) (s : CPU) : Prop where
  text : PointFieldLinkage f base s
  aligned : base.toNat % 2 = 0
  floor : PointByteArea s (s.reg 2#5 - 64#64) (64 + f.locals)
  output : PointByteArea s (s.reg 8#5) 128
  coefficient : f = .addition → PointCoefficientRead s (base + 3080#64)

theorem PointCoefficientRead.copy {s t : CPU} {addr : Addr} (literal : PointCoefficientRead s addr)
    (read : s.mem.canRead addr 32 = true → t.mem.canRead addr 32 = true) :
    PointCoefficientRead t addr := ⟨literal.ram, literal.aligned, read literal.read⟩

private theorem fieldOffsetEven (f : PointOperation) (op : FieldOperation) :
    f.fieldOffset op % 2 = 0 := by cases f <;> cases op <;> decide

private theorem hasCoefficient (f : PointOperation) (i : Fin f.callCount)
    (h : (f.callAt i.val).right = .twiceCoefficient) : f = .addition := by
  cases f
  · rfl
  · have none : ∀ i : Fin PointOperation.doubling.callCount, (match (PointOperation.doubling.callAt i.val).right with
        | .data _ => true | .twiceCoefficient => false) = true := by decide +kernel
    have found := none i
    rw [h] at found
    cases found

set_option maxRecDepth 16384 in
private theorem leafFromFieldMemory (op : FieldOperation) (s : CPU)
    (words : FieldMulBytes s) (even : s.pc.toNat % 2 = 0)
    (text : CallerText op.image s.pc (pointFieldExtent op) s) :
    SegmentAccess op.image op.program s (execute op.program s) := by
  cases op
  · exact fieldAdd_fromMemory words.toFieldBytes text even (by decide +kernel)
  · exact fieldSub_fromMemory words.toFieldBytes text even (by decide +kernel)
  · exact fieldMul_fromMemory words text even (by decide +kernel)

private theorem PointBodyMemory.after {f : PointOperation} {base : Addr} {s t : CPU} {P : Addr → Prop}
    (start : PointBodyMemory f base s) (path : BorrowedPhase P s t)
    (sp : t.reg 2#5 = s.reg 2#5) (dest : t.reg 8#5 = s.reg 8#5) :
    PointBodyMemory f base t := by
  obtain ⟨_, ran⟩ := path
  refine ⟨⟨start.text.core.native ran, fun op => (start.text.field op).native ran⟩, start.aligned, ?_, ?_, ?_⟩
  · rw [sp]
    exact start.floor.copy ran.permissions ran.keepsRead
  · rw [dest]
    exact start.output.copy ran.permissions ran.keepsRead
  · intro h
    exact (start.coefficient h).copy (ran.keepsRead _ _)

set_option maxRecDepth 8192 in
private noncomputable def admitPointFieldCall {f : PointOperation} {base : Addr} {s : CPU}
    (i : Fin f.callCount) (grant : PointBodyMemory f base s)
    (pc : s.pc = base + BitVec.ofNat 64 (callStart f i.val)) :
    PointFieldPlacement f (f.callAt i.val) s := by
  let call := f.callAt i.val
  let u := call.entry f s
  have branch := pointFieldBranch_fromText i grant.text.core pc grant.aligned
  have placed := pointFieldMemory_fromArgs i grant.floor grant.output pc
    (fun literal => grant.coefficient (hasCoefficient f i literal))
  have site : (execute call.prepare s).pc = base + BitVec.ofNat 64 call.callOffset := by
    rw [(prepare_context call s).pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun k : Nat => base + BitVec.ofNat 64 k) (preparedWidth f i)
  have shape := pointField_entered f call base s site
  have opEven : u.pc.toNat % 2 = 0 := by
    rw [show u.pc = _ from shape.next]
    exact forwardEven _ _ grant.aligned (fieldOffsetEven f call.operation)
  have code : CallerText call.operation.image u.pc (pointFieldExtent call.operation) u := by
    rw [show u.pc = _ from shape.next]
    have code := grant.text.field call.operation
    refine ⟨?_, code.ram, ?_, code.length⟩
    · intro j fit
      change UInt8.ofBitVec (u.mem.read8 _) = _
      rw [show u.mem = s.mem from shape.mem]
      exact code.loaded j fit
    · rw [show u.mem = s.mem from shape.mem]
      exact code.exec
  exact ⟨branch, leafFromFieldMemory call.operation u placed opEven code⟩

set_option maxRecDepth 8192 in
private theorem pointFieldPrefix {f : PointOperation} {base : Addr} {s : CPU}
    (grant : PointBodyMemory f base s)
    (pc : s.pc = base + BitVec.ofNat 64 (callStart f 0))
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem)
    (n : Nat) (fit : n ≤ f.callCount) :
    BorrowedPhase scope.protected s (fieldCallsRun f s n) ∧
      (∀ i : Fin f.callCount, i.val < n →
        Nonempty (PointFieldPlacement f (f.callAt i.val) (fieldCallsRun f s i.val))) := by
  let schedule := pointCallSchedule f base s grant.aligned pc
  induction n with
  | zero => exact ⟨⟨[], .nil _⟩, fun _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
  | succ n ih =>
    let i : Fin f.callCount := ⟨n, by omega⟩
    let current := fieldCallsRun f s i.val
    obtain ⟨prior, each⟩ := ih (by omega)
    have sp := schedule.keeps n (by omega) 2#5 (.inl rfl)
    have dst := schedule.keeps n (by omega) 8#5 (.inr (.inl rfl))
    have here := grant.after prior sp dst
    have reached := callAtPC f base s grant.aligned pc n i.isLt
    let placed : PointFieldPlacement f (f.callAt i.val) current := admitPointFieldCall i here reached
    have checked := fieldCalls_checked f i
    have step := pointField_borrowed f (f.callAt i.val) current placed checked.1 checked.2 (fieldCall_decode f i)
      (rights.preserved prior.permissions)
    refine ⟨prior.trans step, fun k hit => ?_⟩
    by_cases small : k.val < n
    · exact each k small
    · have eq : k = i := Fin.ext (by change k.val = n; omega)
      subst k
      exact ⟨placed⟩

noncomputable def pointFields_fromMemory {f : PointOperation} {base : Addr} {s : CPU}
    (grant : PointBodyMemory f base s) (pc : s.pc = base + BitVec.ofNat 64 (callStart f 0))
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    FieldCallsPlacement f s :=
  ⟨fun i => Classical.choice ((pointFieldPrefix grant pc rights f.callCount (Nat.le_refl _)).2 i i.isLt)⟩

end Crypto.Ed25519.PublicKey.RISCV64
