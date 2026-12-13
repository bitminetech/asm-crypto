import Proofs.KzgValidateG1.RISCVScheduledStep
import Proofs.BlsKeyValidatePoint.RISCVFrames

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.KzgValidateG1.Image (riscvInstructions)
open Crypto.Keccak256 (DecodedBytes)
open Crypto.AES128CTR.RISCV64 (validAES Op)
open Crypto.BlsKeyValidatePoint.RISCV64 (Projection NoWrite)
open Crypto.ARM64.Imported (readSized_cells_eq canRead_cells_eq allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (within_scope)

def Event.owned (scope : BorrowScope) (e : Event) : Prop :=
  ∀ a ∈ e.accesses, CallAccess scope a

def Event.allowed (e : Event) (mem : Arm64.Memory) : Prop :=
  match e with
  | .baseline xs => xs.all (Access.permitted mem) = true
  | .halfword _ addr => addr.toNat % 2 = 0 ∧ mem.canRead addr 2 = true

theorem Event.allowed_agree {scope : BorrowScope} {e : Event} {s t : CPU}
    (owns : e.owned scope) (same : BorrowAgreement scope.protected s t)
    (allowed : e.allowed s.mem) : e.allowed t.mem := by
  cases e with
  | baseline xs =>
    apply List.all_eq_true.mpr
    intro a hit
    have right := owns (memoryEvent a) (List.mem_map_of_mem hit)
    rw [← a.permitted_agrees _ _ _ same.memory (within_scope right)]
    exact List.all_eq_true.mp allowed a hit
  | halfword pc addr =>
    have right := owns (halfRead addr) (by simp [Event.accesses])
    have cells j (bound : j < 2) := same.memory _ (right.1 _ ⟨j, bound, rfl⟩)
    exact ⟨allowed.1, (canRead_cells_eq _ _ _ _ cells).symm.trans allowed.2⟩

private theorem halfword_cells {scope : BorrowScope} {s t : CPU}
    (same : BorrowAgreement scope.protected s t) {p : Addr} (owned : CallAccess scope (halfRead p)) :
    (s.mem.read16 p).zeroExtend 64 = (t.mem.read16 p).zeroExtend 64 := by
  exact readSized_cells_eq s.mem t.mem p .H16 false (fun j bound => same.memory _ (owned.1 _ ⟨j,bound,rfl⟩))

theorem Operation.observe_agree {P : Addr → Prop} {s t : CPU} (op : Operation) (h : BorrowAgreement P s t) :
    op.observe s = op.observe t := by
  cases op with
  | baseline op => exact congrArg Event.baseline (op.accesses_agree h)
  | loadUnsignedHalf d b i => simp [Operation.observe, h.pc, CPU.reg, h.registers]

theorem Operation.step_agree {scope : BorrowScope} {s t : CPU} (op : Operation)
    (owns : (op.observe s).owned scope) (same : BorrowAgreement scope.protected s t) :
    BorrowAgreement scope.protected (op.step s) (op.step t) := by
  cases op with
  | baseline op =>
    exact op.step_agrees same (fun a ha => within_scope (owns _ (List.mem_map_of_mem ha)))
  | loadUnsignedHalf d b i =>
    have regs : s.reg b = t.reg b := by simp [CPU.reg, same.registers]
    have read := halfword_cells same (owns (halfRead (s.reg b + i)) (by simp [Operation.observe, Event.accesses]))
    refine ⟨by simp [Operation.step, same.pc], ?_, same.memory⟩
    change (s.regs.set d.toNat ((s.mem.read16 (s.reg b + i)).zeroExtend 64) d.isLt) =
      (t.regs.set d.toNat ((t.mem.read16 (t.reg b + i)).zeroExtend 64) d.isLt)
    rw [← regs, read, same.registers]

theorem Operation.permission (op : Operation) (s : CPU) (p : Addr) :
    (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | baseline op => exact op.permissions s p
  | loadUnsignedHalf => rfl

theorem Operation.frame (op : Operation) (s : CPU) (p : Addr)
    (forbid : ∀ a ∈ (op.observe s).accesses, ¬a.writes p) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | baseline op =>
    apply Projection.frame .aes op s p
    intro a member
    exact forbid _ (List.mem_map_of_mem member)
  | loadUnsignedHalf => rfl

inductive AtSite (base : Addr) (s : CPU) : Operation → Prop where
  | baseline {offset : Nat} {op : Op}
      (site : DecodedBytes decodeChunk Operation.width riscvInstructions 0 offset (.baseline op))
      (valid : validAES op = true) (pc : s.pc = base + BitVec.ofNat 64 offset) :
      AtSite base s (.baseline op)
  | halfword (pc : s.pc = base + 48#64) :
      AtSite base s (.loadUnsignedHalf 6 9 2)

theorem AtSite.pc_agree {base : Addr} {P : Addr → Prop} {s t : CPU} {op : Operation}
    (site : AtSite base s op) (same : BorrowAgreement P s t) : AtSite base t op := by
  cases site with
  | baseline found valid pc => exact .baseline found valid (same.pc.symm.trans pc)
  | halfword pc => exact .halfword (same.pc.symm.trans pc)

inductive Plan (base : Addr) (scope : BorrowScope) : CPU → List Event → CPU → Prop where
  | nil (s : CPU) : Plan base scope s [] s
  | cons {s t : CPU} {op : Operation} {tail : List Event}
      (site : AtSite base s op) (even : s.pc.toNat % 2 = 0)
      (owned : (op.observe s).owned scope) (allowed : (op.observe s).allowed s.mem)
      (later : Plan base scope (op.step s) tail t) :
      Plan base scope s (op.observe s :: tail) t

theorem Plan.append {base : Addr} {scope : BorrowScope} {s t u : CPU} {a b : List Event}
    (first : Plan base scope s a t) (thenRun : Plan base scope t b u) :
    Plan base scope s (a ++ b) u := by
  induction first with
  | nil => exact thenRun
  | cons site even own allow rest ih => exact .cons site even own allow (ih thenRun)

inductive WrapperRun {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List Event → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : WrapperRun env tick m s [] m s
  | cons {op : Operation} {tick : Nat} {m n f : Machine} {s t out : CPU} {e : Event} {es : List Event}
      (inst : ScheduledStep env op tick m s e n t)
      (later : WrapperRun env (tick + 1) n t es f out) :
      WrapperRun env tick m s (e :: es) f out

theorem Plan.schedule {base : Addr} {scope : BorrowScope} {s out : CPU} {es : List Event}
    (plan : Plan base scope s es out) {env : MemorySchedule scope.protected} {tick : Nat} {m : Machine} {t : CPU}
    (image : ScheduledCode env riscvInstructions base t) (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (same : BorrowAgreement scope.protected s t) (board : ScalarBoard m) (related : StateAgrees m t) :
    ∃ f final, WrapperRun env tick m t es f final ∧
      BorrowAgreement scope.protected out final ∧ StateAgrees f final ∧ SystemRegistersAgree m f := by
  induction plan generalizing t tick m with
  | nil s => exact ⟨m,t,.nil _ _ _,same,related,fun _ _ => rfl⟩
  | @cons s out op tail site even owns allowed later ih =>
    let live := t.write (env.advance tick t)
    let stepped := op.step live
    have overlay : BorrowAgreement scope.protected s live :=
      same.trans ⟨rfl, rfl, env.preserves tick t⟩
    have observation := op.observe_agree overlay
    have owned : (op.observe t).owned scope := (op.observe_agree same) ▸ owns
    have allowedNow := Event.allowed_agree owns overlay allowed
    have siteNow := site.pc_agree same
    have aligned : t.pc.toNat % 2 = 0 := same.pc ▸ even
    have nextAgreement : BorrowAgreement scope.protected (op.step s) stepped := op.step_agree owns overlay
    have nextImage : ScheduledCode env riscvInstructions base stepped :=
      (ScheduledCodeFrame.step (tick := tick) (s := t) (next := stepped)
        (op.permission live)
        (fun p exec => by
          cases op with
          | baseline concrete =>
            have perm : (concrete.accesses live).all (fun a => a.permitted live.mem) = true := by
              rw [← concrete.accesses_agree overlay]
              exact allowedNow
            have flag : (live.mem.perm p).x = true := exec
            exact concrete.protected_cell live p perm (by rw [flag]; cases (live.mem.perm p).w <;> rfl)
          | loadUnsignedHalf => rfl)
        (.nil _ _)).keep image
    have head : ∃ n, ScheduledStep env op tick m t (op.observe s) n stepped := by
      have sameObs := op.observe_agree same
      cases siteNow with
      | baseline found valid pc =>
        have grants := Event.allowed_agree owns overlay allowed
        rw [sameObs] at grants ⊢
        exact scheduled_baseline found pc aligned image board related valid grants
          (fun a member => owned _ (List.mem_map_of_mem member)) ram
      | halfword pc =>
        have grants := Event.allowed_agree owns overlay allowed
        rw [sameObs] at grants ⊢
        exact scheduled_halfword pc aligned grants.1 image board related grants.2
          (owned _ (by simp [Operation.observe, Event.accesses])) ram
    obtain ⟨n, leg⟩ := head
    obtain ⟨f, final, rest, agree, view, stable⟩ :=
      ih nextImage nextAgreement (board.of_system leg.system) leg.related
    exact ⟨f, final, .cons leg rest, agree, view, leg.system.trans stable⟩

end Crypto.KzgValidateG1.RISCV64
