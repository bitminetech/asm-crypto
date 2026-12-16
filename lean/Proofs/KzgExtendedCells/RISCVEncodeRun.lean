import Proofs.KzgFrToBytes.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
namespace Crypto.Kzg.FrToBytes.RISCV64.Nested

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.Kzg.FrCanonical.RISCV64 (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (loaded Op)
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (toLE)


variable {base : Addr} {parent : BorrowScope}

def CanRead (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu).protected p → outer.protected p
def CanUse (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu).exclusive p → outer.exclusive p

open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.Kzg.FrCanonical.RISCV64 (code_frame)
open private transport borrowedCall from Proofs.KzgFrToBytes.RISCVEqual
open private Image.valid Image.certificate from Proofs.KzgFrToBytes.RISCVSchedule

abbrev Native {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env

def Fixed (c : Invocation base) (es : List (List Access)) :=
  ∃ a b d e f, Path c a b d e f ∧ es = events a b d e f

theorem public_events {c d : Invocation base} {es fs : List (List Access)}
    (same : SamePublic c d) (x : Fixed c es) (y : Fixed d fs) : es = fs := by
  obtain ⟨_,_,_,_,_,a,rfl⟩ := x
  obtain ⟨_,_,_,_,_,b,rfl⟩ := y
  exact public_trace same a b

structure Run (c : Invocation base) (env : MemorySchedule parent.protected) (tick : Nat) (m : Machine)
    (es : List (List Access)) (n : Machine) (out : CPU) : Prop where
  path : Native env tick m c.cpu es n out
  state : StateAgrees n out
  system : SystemRegistersAgree m n
  result : Result c out
  kept : ∀ p, parent.protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p
  access : ∀ e ∈ es, ∀ a ∈ e, CallAccess parent (memoryEvent a)
  bound : es.length ≤ stepBound
  fixed : Fixed c es

private structure Phase (base : Addr) (env : MemorySchedule parent.protected) (initial : Machine)
    (serial actual : CPU) (machine : Machine) : Prop where
  agrees : BorrowAgreement parent.protected serial actual
  native : StateAgrees machine actual
  system : SystemRegistersAgree initial machine
  code : ∀ r : Image, ScheduledCode env r.bytes (r.address base) actual

def Safe (scope : BorrowScope) (es : List (List Access)) :=
  ∀ e ∈ es, ∀ access ∈ e, CallAccess scope (memoryEvent access)

private theorem piece (env : MemorySchedule parent.protected) {initial : Machine}
    (ram : ∀ p, parent.protected p → RAMWindow p 1) (board : ScalarBoard initial) (r : Image)
    {before after actual : CPU} {machine : Machine} (start : Phase base env initial before actual machine)
    {ops : List Op} {events : List (List Access)} (proof : Replay r.bytes (r.address base) before ops events after)
    (tick : Nat) (permitted : Safe parent events) :
    ∃ last m, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick machine actual events m last ∧
      Phase base env initial after last m := by
  let code := start.code r
  obtain ⟨out, ran, held⟩ := proof.scheduled env tick start.agrees
    (fun e he access item => within_scope (permitted e he access item)) code.held
  have facts := ran.placement code.image code.place code.held code.executable
    (fun e he access item kind => data_window_of_scope (permitted e he access item) ram kind)
  obtain ⟨m, native, agrees, system⟩ :=
    ran.to_sail facts (Image.valid r) (Image.certificate r) (board.of_system start.system) start.native
  exact ⟨out, m, native, ⟨held, agrees, start.system.trans system,
    fun i => (code_frame ran).keep (start.code i)⟩⟩

theorem run (c : Invocation base) (env : MemorySchedule parent.protected) (tick : Nat) (m : Machine)
    (protect : CanRead c parent) (use : CanUse c parent)
    (ram : ∀ p, parent.protected p → RAMWindow p 1) (board : ScalarBoard m) (initial : StateAgrees m c.cpu)
    (code : ∀ r : Image, ScheduledCode env r.bytes (r.address base) c.cpu) :
    ∃ es n out, Run c env tick m es n out := by
  obtain ⟨a, b, d, e, f, path⟩ := c.native_path
  obtain ⟨va, vb, vd, ve, vf, view⟩ := (borrowedCall c).native_path
  have comparable : SamePublic c (borrowedCall c) := ⟨rfl, rfl, rfl, rfl⟩
  have allowed : Allowed c (events a b d e f) := by
    rw [public_trace comparable path view]
    exact view.allowed (restricted_scope (scope base c.cpu) c.cpu.mem)
  have bound : (events a b d e f).length ≤ stepBound := by
    simp only [events, List.length_append, path.start.event_count, path.child.wrapper.event_count,
      path.child.inner.event_count, path.child.tail.event_count, path.exit.event_count, stepBound,
      Crypto.Kzg.FrCanonical.RISCV64.stepBound, Nat.add_assoc, Nat.le_refl]
  have owned : Safe parent (events a b d e f) := by
    intro ev he a ha
    have g := allowed ev he a ha
    exact ⟨fun p h => protect p (g.1 p h), fun p h => use p (g.2.1 p h), g.2.2⟩
  have start : Phase base env m c.cpu c.cpu m :=
    ⟨BorrowAgreement.refl _ _, initial, fun _ _ => rfl, code⟩
  have allowA : Safe parent a := fun event h => owned event (by simp [events, h])
  have allowB : Safe parent b := fun event h => owned event (by simp [events, h])
  have allowD : Safe parent d := fun event h => owned event (by simp [events, h])
  have allowE : Safe parent e := fun event h => owned event (by simp [events, h])
  have allowF : Safe parent f := fun event h => owned event (by simp [events, h])
  obtain ⟨s₁, m₁, n₁, q₁⟩ := piece env ram board .wrapper start path.start tick allowA
  obtain ⟨s₂, m₂, n₂, q₂⟩ := piece env ram board (.child .canonical) q₁ path.child.wrapper (tick + a.length) allowB
  obtain ⟨s₃, m₃, n₃, q₃⟩ := piece env ram board (.child .multiply) q₂ path.child.inner (tick + a.length + b.length) allowD
  obtain ⟨s₄, m₄, n₄, q₄⟩ := piece env ram board (.child .canonical) q₃ path.child.tail (tick + a.length + b.length + d.length) allowE
  obtain ⟨s₅, m₅, n₅, q₅⟩ := piece env ram board .wrapper q₄ path.exit (tick + a.length + b.length + d.length + e.length) allowF
  have pair := n₁.append n₂
  have throughProduct := pair.append (by simpa only [List.length_append, Nat.add_assoc] using n₃)
  have throughChild := throughProduct.append (by simpa only [List.length_append, Nat.add_assoc] using n₄)
  have full := throughChild.append (by simpa only [List.length_append, Nat.add_assoc] using n₅)
  have same : BorrowAgreement (scope base c.cpu).protected (finished c) s₅ :=
    ⟨q₅.agrees.pc,q₅.agrees.registers,fun p hp => q₅.agrees.memory p (protect p hp)⟩
  refine ⟨_,_,_,full,q₅.native,q₅.system,transport path same,?_,owned,bound,⟨_,_,_,_,_,path,rfl⟩⟩
  obtain ⟨_, product⟩ := path.product
  exact fun p hp off => (q₅.agrees.memory p hp).symm.trans (c.finished_frame product path.result p off)

end Crypto.Kzg.FrToBytes.RISCV64.Nested
