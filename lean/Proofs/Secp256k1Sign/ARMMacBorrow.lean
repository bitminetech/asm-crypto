import Proofs.Secp256k1Sign.ARMMacCore
import Proofs.HMACSHA256.ARM64EntryProfileSchedule

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.HMACSHA256.ARM64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

theorem MacResources.covered {fast os base sp s a scope} (g : MacResources fast os base sp s a)
    (permissions : ScopedPermissions scope s.mem)
    (text : ∀ p, profileEntryLinked fast os base p → scope.protected p) :
    NestedScope (profileEntryScope fast os base s 56 128 200) scope := by
  have l : MacLayout sp (s.sp) (s.readReg64 .x0) (s.readReg64 .x1)
      (s.readReg64 .x2) (s.readReg64 .x3) 0 (profileEntryFrameBytes fast) :=
    mac_layout g.ptr.lower g.ptr.upper g.align (by decide) (by cases fast <;> decide)
      (by simpa using g.ptr.stack) g.key g.msg g.ptr.scratch g.ptr.tag
  have cell (p) (h : MacCell sp p) : scope.exclusive p := by
    apply permissions.write
    have w := (allPerm_true_iff s.mem (fun q => q.w && !q.x) p 1).mp (g.write p h).2 0 (by decide)
    simpa using w
  have owned (p) (h : (profileEntryScope fast os base s 56 128 200).exclusive p) : scope.exclusive p := by
    apply cell
    rcases h with work | buf | tag
    · exact l.stackRange p work
    · exact l.scratchRange p buf
    · exact l.macRange p tag
  refine ⟨?_,owned⟩
  intro p h
  rcases h with (code | key | msg) | work
  · exact text p code
  · exact .inr (cell p (l.keyRange p key))
  · exact .inr (cell p (l.messageRange p msg))
  · exact .inr (owned p work)

theorem MacCore.scoped {fast os base a fp j s c events o scope}
    (h : MacCore fast os base a fp j s c events o)
    (permissions : ScopedPermissions scope (macEntry os j s).mem) :
    ScopedPermissions scope o.cpu.mem := by
  have outside (p) (free : ¬ scope.exclusive p) :
      o.cpu.mem.perm p = (macEntry os j s).mem.perm p := by
    have away : ¬ MacCell s.sp p := by
      intro hit
      apply free
      apply permissions.write
      have w := (allPerm_true_iff _ (fun q => q.w && !q.x) p 1).mp (h.child.write p hit).2 0 (by decide)
      simpa using w
    have kept := h.output.kept p (by unfold MacUntouched; unfold MacCell at away; omega)
    rw [h.front.called.memory,h.front.setup.memory]
    simp only [Arm64.Memory.perm,kept]
  constructor
  · intro p hp
    by_cases f : scope.exclusive p
    · exact .inr f
    · exact permissions.read p (outside p f ▸ hp)
  · intro p hp
    by_cases f : scope.exclusive p
    · exact .inr f
    · exact permissions.execute p (outside p f ▸ hp)
  · intro p hp
    by_cases f : scope.exclusive p
    · exact f
    · exact permissions.write p (outside p f ▸ hp)

theorem MacCore.schedule {fast os base a fp j s c events o scope}
    (h : MacCore fast os base a fp j s c events o)
    (permissions : ScopedPermissions scope (macEntry os j s).mem)
    (text : ∀ p, profileEntryLinked fast (macSystem os) (base + destination os .mac) p → scope.protected p)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (actual : Arm64.State)
    (regs : CPUProjection (macEntry os j s) = CPUProjection actual)
    (cells : SameCellsOn scope.protected (macEntry os j s).mem actual.mem) :
    ∃ out, EntryScheduled fast (macSystem os) (base + destination os .mac) env tick actual events out ∧
      CPUProjection o.cpu = CPUProjection out ∧ SameCellsOn scope.protected o.cpu.mem out.mem ∧
      ∀ e ∈ events, CallAccess scope (observedAccessEvent e) := by
  have coverage := h.child.covered permissions text
  obtain ⟨restricted, rights⟩ := profile_entry_restricted_caller h.entryCall
  obtain ⟨_,_,alt,res,_⟩ := profile_entry_serial _ _ _ ⟨_,fp⟩ _ _ _ _ _ _ restricted
  have same := h.serial.same_trace alt ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have owned := alt.owned rights res.live
  rw [← same] at owned
  have outer e he := lift_sha_access (owned e he) coverage.readable coverage.writable
  have code (i : Nat) (hi : i < (Crypto.ARM64.Imported.program (profileEntrySHA fast (macSystem os)
      (base + destination os .mac))).code.length) :
      scope.protected (profileEntrySHA fast (macSystem os) (base + destination os .mac) + BitVec.ofNat 64 i) := by
    rw [program_code_length] at hi
    have enough : 896 ≤ (profileEntrySHAText fast (macSystem os) (base + destination os .mac)).bytes := by
      cases fast
      · exact Nat.le_refl 896
      · exact (show 896 ≤ 960 by decide)
    have hit := caller_region_contains_offset _ h.child.shaTextValid i (hi.trans_le enough)
    cases fast <;> exact text _ (.inr (.inr (.inr hit)))
  obtain ⟨out,run,cpu,mem⟩ := h.serial.schedule_in_scope env outer h.result.live code tick actual regs cells
  exact ⟨out,run,cpu,mem,outer⟩

end Crypto.Secp256k1.Sign.ARM64
