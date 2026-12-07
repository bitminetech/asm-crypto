import Proofs.SHA512Blocks.ARM64PermissionLocality
import Proofs.Ed25519PublicKey.ARM64LinkedSchedulingCore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (local_cases extraScalar)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct variableShift_memory skipProduct_memory)
open Crypto.ChaCha20.ARM64 (execute)

structure PermissionRefines (region : BitVec 64 → Prop) (serial actual : Arm64.Memory) : Prop where
  octets : SameOctetsOn region serial actual
  read : ∀ p, region p → (serial.perm p).r = true → (actual.perm p).r = true
  write : ∀ p, region p → ((serial.perm p).w && !(serial.perm p).x) = true →
    ((actual.perm p).w && !(actual.perm p).x) = true
  fetch : ∀ p, region p → (serial.perm p).x = true → (actual.perm p).x = true
  materialized : ∀ p, region p → actual.isLazyFree p = false

structure DataPermissionRefines (region : BitVec 64 → Prop) (serial actual : Arm64.Memory) : Prop where
  octets : SameOctetsOn region serial actual
  read : ∀ p, region p → (serial.perm p).r = true → (actual.perm p).r = true
  write : ∀ p, region p → ((serial.perm p).w && !(serial.perm p).x) = true →
    ((actual.perm p).w && !(actual.perm p).x) = true
  materialized : ∀ p, region p → actual.isLazyFree p = false

def PermissionRefines.data {region : BitVec 64 → Prop} {serial actual : Arm64.Memory}
    (refines : PermissionRefines region serial actual) : DataPermissionRefines region serial actual :=
  ⟨refines.octets, refines.read, refines.write, refines.materialized⟩

private theorem noLazySpan (m : Arm64.Memory) (address : BitVec 64) (n : Nat)
    (clean : ∀ j < n, m.isLazyFree (address + BitVec.ofNat 64 j) = false) :
    m.allNoLazyFree address n = true := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have start := clean 0 (by omega)
    simp only [BitVec.add_zero] at start
    simp only [Arm64.Memory.allNoLazyFree, start, Bool.not_false, Bool.true_and]
    apply ih
    intro j fits
    have a : address + 1#64 + BitVec.ofNat 64 j = address + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.ofNat_add]
      ac_rfl
    rw [a]
    exact clean _ (by omega)

private theorem DataPermissionRefines.allows {region : BitVec 64 → Prop} {s t : Arm64.Memory}
    (refines : DataPermissionRefines region s t) (a : DataAccess)
    (protectedBytes : ∀ j < a.bytes, region (a.address + BitVec.ofNat 64 j))
    (legal : a.Allowed s) : a.Allowed t := by
  cases write : a.write
  · simp only [DataAccess.Allowed, write, Bool.false_eq_true, if_false, Arm64.Memory.canRead, Bool.and_eq_true] at legal ⊢
    refine ⟨(allPerm_true_iff _ _ _ _).mpr ?_, noLazySpan _ _ _ (fun j fits =>
      refines.materialized _ (protectedBytes j fits))⟩
    intro j fits
    exact refines.read _ (protectedBytes j fits) ((allPerm_true_iff _ _ _ _).mp legal.1 j fits)
  · simp only [DataAccess.Allowed, write, if_true, Arm64.Memory.canWrite] at legal ⊢
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fits
    exact refines.write _ (protectedBytes j fits) ((allPerm_true_iff _ _ _ _).mp legal j fits)

private theorem extraStepMemory {i : Arm64.Instr} (extra : extraScalar i = true) (s : Arm64.State) :
    (execute i s).mem = s.mem := by
  cases i <;> simp only [extraScalar, Bool.false_eq_true] at extra
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
  all_goals repeat' split
  all_goals simp [Arm64.State.writeReg]

private theorem memoryOrPermitted {i : Arm64.Instr} (allowed : linkedInstruction i = true) :
    permittedInstruction i = true ∨ ∀ s, (execute i s).mem = s.mem ∧ dataAccesses i s = [] := by
  simp only [linkedInstruction, Bool.or_eq_true] at allowed
  rcases allowed with localForm | special
  · rcases local_cases localForm with basic | extra
    · exact .inl basic
    · refine .inr fun s => ⟨extraStepMemory extra s, ?_⟩
      cases i <;> simp only [extraScalar, Bool.false_eq_true] at extra
      all_goals rfl
  · right
    cases i with
    | bl _ => exact fun _ => ⟨rfl, rfl⟩
    | _ =>
      simp only [linkedControl, decide_eq_true_eq] at special
      rcases special with shape | shape | shape
      · exact shape.symm ▸ (show ∀ s, (execute scalarShift s).mem = s.mem ∧ dataAccesses scalarShift s = [] from
          fun s => by cases s; exact ⟨rfl, rfl⟩)
      · exact shape.symm ▸ (show ∀ s, (execute variableShift s).mem = s.mem ∧ dataAccesses variableShift s = [] from
          fun s => ⟨variableShift_memory s, rfl⟩)
      · exact shape.symm ▸ (show ∀ s, (execute skipProduct s).mem = s.mem ∧ dataAccesses skipProduct s = [] from
          fun s => ⟨skipProduct_memory s, rfl⟩)

private theorem scopeCovers {scope : BorrowScope} {s : Arm64.State} {i : Arm64.Instr}
    (rules : ScopedPermissions scope s.mem) (live : (execute i s).status = .Running)
    (form : linkedInstruction i = true) : ProtectedAccesses scope.protected i s := by
  intro a present j fits
  have grants := linked_accesses form s live a present
  cases kind : a.write
  · simp only [DataAccess.Allowed, kind, Bool.false_eq_true, if_false, Arm64.Memory.canRead, Bool.and_eq_true] at grants
    exact rules.read _ ((allPerm_true_iff _ _ _ _).mp grants.1 j fits)
  · simp only [DataAccess.Allowed, kind, if_true, Arm64.Memory.canWrite] at grants
    exact .inr (rules.write _ ((allPerm_true_iff _ _ _ _).mp grants j fits))

theorem linked_step_refines_data {scope : BorrowScope} {s t : Arm64.State} {i : Arm64.Instr}
    (form : linkedInstruction i = true) (live : (execute i s).status = .Running)
    (rules : ScopedPermissions scope s.mem) (cpu : CPUProjection s = CPUProjection t)
    (refines : DataPermissionRefines scope.protected s.mem t.mem) :
    CPUProjection (execute i s) = CPUProjection (execute i t) ∧
      DataPermissionRefines scope.protected (execute i s).mem (execute i t).mem ∧
      GlobalTail (execute i t) = GlobalTail t := by
  rcases memoryOrPermitted form with basic | pure
  · have cover := scopeCovers rules live form
    have actual (a : DataAccess) (member : a ∈ dataAccesses i s) : a.Allowed t.mem :=
      refines.allows a (cover a member) (linked_accesses form s live a member)
    obtain ⟨regs, octets, _, _, globals⟩ :=
      permitted_projected_permission_locality scope.protected i basic s t cpu refines.octets cover actual live
    have left := linked_keeps_permissions form s
    have right := linked_keeps_permissions form t
    refine ⟨regs, ⟨octets, ?_, ?_, fun p h => permitted_noLazy i basic t p (refines.materialized p h)⟩, globals⟩
    · intro p h
      rw [left p, right p]
      exact refines.read p h
    · intro p h
      rw [left p, right p]
      exact refines.write p h
  · have none : ProtectedAccesses (fun _ => False) i s := by
      intro a present
      rw [(pure s).2] at present
      simp at present
    obtain ⟨regs, _, globals⟩ := linked_interleaves form (fun _ => False) s t cpu
      (fun _ no => no.elim) none live
    exact ⟨regs, by simpa only [(pure s).1, (pure t).1] using refines, globals⟩

theorem linked_step_refines {scope : BorrowScope} {s t : Arm64.State} {i : Arm64.Instr}
    (form : linkedInstruction i = true) (live : (execute i s).status = .Running)
    (rules : ScopedPermissions scope s.mem) (cpu : CPUProjection s = CPUProjection t)
    (refines : PermissionRefines scope.protected s.mem t.mem) :
    CPUProjection (execute i s) = CPUProjection (execute i t) ∧
      PermissionRefines scope.protected (execute i s).mem (execute i t).mem ∧
      GlobalTail (execute i t) = GlobalTail t := by
  have ⟨regs, data, globals⟩ := linked_step_refines_data form live rules cpu refines.data
  refine ⟨regs, ⟨data.octets, data.read, data.write, ?_, data.materialized⟩, globals⟩
  intro p h
  rw [linked_keeps_permissions form s, linked_keeps_permissions form t]
  exact refines.fetch p h

private theorem fetchRefinedAt {scope : BorrowScope} {s t : Arm64.State} {i : Arm64.Instr} {image : Arm64.Program}
    (fetched : image.fetchMem s.mem s.pc = some i) (rules : ScopedPermissions scope s.mem)
    (pc : t.pc = s.pc) (octets : SameOctetsOn scope.protected s.mem t.mem)
    (execCurrent : ∀ j < 4, (t.mem.perm (s.pc + BitVec.ofNat 64 j)).x = true) :
    image.fetchMem t.mem t.pc = some i := by
  have exec := fetchMem_some_canExec image s.mem s.pc i fetched
  have guard := (allPerm_true_iff s.mem (·.x) s.pc 4).mp exec
  have span (j : Nat) (fit : j < 4) : scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rules.execute _ (guard j fit)
  have actualExec : t.mem.canExec s.pc 4 = true :=
    (allPerm_true_iff _ _ _ _).mpr execCurrent
  have octet (j : Nat) (fits : j < 4) := octets _ (span j fits)
  have b0 := octet 0 (by decide)
  have b1 := octet 1 (by decide)
  have b2 := octet 2 (by decide)
  have b3 := octet 3 (by decide)
  have instruction : s.mem.read32 s.pc = t.mem.read32 s.pc := by
    simp only [BitVec.add_zero] at b0
    simp only [Arm64.Memory.read32, BitVec.add_zero, b0, b1, b2, b3]
  simpa only [pc, Arm64.Program.fetchMem, instruction, exec, actualExec] using fetched

private theorem fetchRefined {scope : BorrowScope} {s t : Arm64.State} {i : Arm64.Instr} {image : Arm64.Program}
    (fetched : image.fetchMem s.mem s.pc = some i) (rules : ScopedPermissions scope s.mem)
    (pc : t.pc = s.pc) (refines : PermissionRefines scope.protected s.mem t.mem) :
    image.fetchMem t.mem t.pc = some i := by
  have exec := fetchMem_some_canExec image s.mem s.pc i fetched
  have guard := (allPerm_true_iff s.mem (·.x) s.pc 4).mp exec
  exact fetchRefinedAt fetched rules pc refines.octets (fun j fits =>
    refines.fetch _ (rules.execute _ (guard j fits)) (guard j fits))

theorem LinkedReplay.refined {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay s events out) {scope : BorrowScope} (rules : ScopedPermissions scope s.mem)
    (t : Arm64.State) (cpu : CPUProjection s = CPUProjection t)
    (refines : PermissionRefines scope.protected s.mem t.mem) :
    ∃ actualOut, LinkedReplay t events actualOut ∧ CPUProjection out = CPUProjection actualOut ∧
      PermissionRefines scope.protected out.mem actualOut.mem := by
  induction path generalizing t with
  | nil s live =>
    exact ⟨t, .nil _ ((congrArg Arm64.State.status cpu).symm.trans live), cpu, refines⟩
  | @step s out i events image form live decoded fetched tail ih =>
    have pc : t.pc = s.pc := (congrArg Arm64.State.pc cpu).symm
    have running : t.status = .Running := (congrArg Arm64.State.status cpu).symm.trans live
    have ⟨paired, forNext, _⟩ := linked_step_refines form tail.running rules cpu refines
    obtain ⟨outT, native, agreed, endMem⟩ :=
      ih (rules.transport (linked_keeps_permissions form s)) _ paired forNext
    rw [observation_of_cpu_projections i s t cpu paired]
    exact ⟨outT, .step form running (by rwa [pc]) (fetchRefined fetched rules pc refines) native, agreed, endMem⟩

theorem LinkedReplay.refinedAtFetches {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay s events out) {scope : BorrowScope} (rules : ScopedPermissions scope s.mem)
    (t : Arm64.State) (cpu : CPUProjection s = CPUProjection t)
    (refines : DataPermissionRefines scope.protected s.mem t.mem)
    (fetches : ∀ e ∈ events, ∀ j < 4, (t.mem.perm (e.pc + BitVec.ofNat 64 j)).x = true) :
    ∃ actualOut, LinkedReplay t events actualOut ∧ CPUProjection out = CPUProjection actualOut ∧
      DataPermissionRefines scope.protected out.mem actualOut.mem := by
  induction path generalizing t with
  | nil s live =>
    exact ⟨t, .nil _ ((congrArg Arm64.State.status cpu).symm.trans live), cpu, refines⟩
  | @step s out i events image form live decoded fetched tail ih =>
    have pc : t.pc = s.pc := (congrArg Arm64.State.pc cpu).symm
    have running : t.status = .Running := (congrArg Arm64.State.status cpu).symm.trans live
    have ⟨paired, forNext, _⟩ := linked_step_refines_data form tail.running rules cpu refines
    have first := fetchRefinedAt fetched rules pc refines.octets
      (fetches (instructionObservation i s) List.mem_cons_self)
    have rest (e : InstructionObservation) (hit : e ∈ events) (j : Nat) (fit : j < 4) :
        (((execute i t).mem.perm (e.pc + BitVec.ofNat 64 j)).x) = true :=
      (congrArg (·.x) (linked_keeps_permissions form t _)).trans
        (fetches e (List.mem_cons_of_mem _ hit) j fit)
    obtain ⟨outT, native, agreed, endMem⟩ :=
      ih (rules.transport (linked_keeps_permissions form s)) _ paired forNext rest
    rw [observation_of_cpu_projections i s t cpu paired]
    exact ⟨outT, .step form running (by rwa [pc]) first native, agreed, endMem⟩

private theorem step_refinesAtAccesses {scope : BorrowScope} {s t : Arm64.State} {i : Arm64.Instr}
    (form : linkedInstruction i = true) (live : (execute i s).status = .Running)
    (rules : ScopedPermissions scope s.mem) (cpu : CPUProjection s = CPUProjection t)
    (octets : SameOctetsOn scope.protected s.mem t.mem)
    (granted : ∀ a ∈ dataAccesses i s, a.Allowed t.mem) :
    CPUProjection (execute i s) = CPUProjection (execute i t) ∧
      SameOctetsOn scope.protected (execute i s).mem (execute i t).mem := by
  rcases memoryOrPermitted form with basic | pure
  · obtain ⟨regs, same, _, _, _⟩ := permitted_projected_permission_locality
      scope.protected i basic s t cpu octets (scopeCovers rules live form) granted live
    exact ⟨regs, same⟩
  · have none : ProtectedAccesses (fun _ => False) i s := by
      intro a present
      rw [(pure s).2] at present
      simp at present
    obtain ⟨regs, _, _⟩ := linked_interleaves form (fun _ => False) s t cpu
      (fun _ no => no.elim) none live
    exact ⟨regs, by simpa only [(pure s).1, (pure t).1] using octets⟩

private theorem notLazyAt (m : Arm64.Memory) (base : BitVec 64) (n : Nat)
    (clean : m.allNoLazyFree base n = true) (j : Nat) (fit : j < n) :
    m.isLazyFree (base + BitVec.ofNat 64 j) = false := by
  induction n generalizing base j with
  | zero => omega
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at clean
    cases j with
    | zero => simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using clean.1
    | succ j =>
      change m.isLazyFree (base + BitVec.ofNat 64 (j + 1)) = false
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl,
        BitVec.add_comm (BitVec.ofNat 64 j) 1#64, ← BitVec.add_assoc]
      exact ih _ clean.2 j (by omega)

private theorem allowedAfterLinked {s : Arm64.State} {i : Arm64.Instr}
    (form : linkedInstruction i = true) (a : DataAccess) (ok : a.Allowed s.mem) :
    a.Allowed (execute i s).mem := by
  have permissions := linked_keeps_permissions form s
  rcases flag : a.write with _ | _
  · simp only [DataAccess.Allowed, flag, Bool.false_eq_true, if_false, Arm64.Memory.canRead, Bool.and_eq_true] at ok ⊢
    refine ⟨(allPerm_true_iff _ _ _ _).mpr (fun j fit => ?_), ?_⟩
    · rw [permissions]
      exact (allPerm_true_iff _ _ _ _).mp ok.1 j fit
    · apply noLazySpan
      intro j fit
      have original := notLazyAt _ _ _ ok.2 j fit
      rcases memoryOrPermitted form with basic | pure
      · exact permitted_noLazy i basic s _ original
      · simpa only [(pure s).1] using original
  · simp only [DataAccess.Allowed, flag, if_true, Arm64.Memory.canWrite] at ok ⊢
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fit
    rw [permissions]
    exact (allPerm_true_iff _ _ _ _).mp ok j fit

set_option maxRecDepth 8192 in
theorem LinkedReplay.refinedAtAccesses {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay s events out) {scope : BorrowScope} (rules : ScopedPermissions scope s.mem)
    (t : Arm64.State) (cpu : CPUProjection s = CPUProjection t)
    (octets : SameOctetsOn scope.protected s.mem t.mem)
    (fetches : ∀ e ∈ events, ∀ j < 4, (t.mem.perm (e.pc + BitVec.ofNat 64 j)).x = true)
    (data : ∀ e ∈ events, ∀ a ∈ e.accesses, a.Allowed t.mem) :
    ∃ actualOut, LinkedReplay t events actualOut ∧ CPUProjection out = CPUProjection actualOut ∧
      SameOctetsOn scope.protected out.mem actualOut.mem := by
  induction path generalizing t with
  | nil s live =>
    exact ⟨t, .nil _ ((congrArg Arm64.State.status cpu).symm.trans live), cpu, octets⟩
  | @step s out i events image form live decoded fetched tail ih =>
    have pc : t.pc = s.pc := (congrArg Arm64.State.pc cpu).symm
    have running : t.status = .Running := (congrArg Arm64.State.status cpu).symm.trans live
    have allowed : ∀ a ∈ dataAccesses i s, a.Allowed t.mem :=
      data (instructionObservation i s) List.mem_cons_self
    obtain ⟨paired, next⟩ := step_refinesAtAccesses form tail.running rules cpu octets allowed
    have head := fetchRefinedAt fetched rules pc octets (fetches (instructionObservation i s) List.mem_cons_self)
    have nextFetch (e : InstructionObservation) (hit : e ∈ events) (j : Nat) (fit : j < 4) :
        (((execute i t).mem.perm (e.pc + BitVec.ofNat 64 j)).x) = true :=
      (congrArg (·.x) (linked_keeps_permissions form t _)).trans (fetches e (List.mem_cons_of_mem _ hit) j fit)
    have nextData (e : InstructionObservation) (hit : e ∈ events) (a : DataAccess) (ha : a ∈ e.accesses) :
        a.Allowed (execute i t).mem :=
      allowedAfterLinked form a (data e (List.mem_cons_of_mem _ hit) a ha)
    obtain ⟨outT, native, agreed, endMem⟩ :=
      ih (rules.transport (linked_keeps_permissions form s)) _ paired next nextFetch nextData
    rw [observation_of_cpu_projections i s t cpu paired]
    exact ⟨outT, .step form running (by rwa [pc]) head native, agreed, endMem⟩

end Crypto.Ed25519.PublicKey.ARM64
