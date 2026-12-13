import Proofs.HMACSHA256.ARM64FinishSHAOwned

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline FinishProfile
open Crypto.ARM64.CallFrame (State)

set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

/-- The permission restriction is used only to prove the local instruction
footprint. The serial and scheduled witnesses start from the original caller. -/
noncomputable def finishRestrictedMemory (scope : BorrowScope) (m : Arm64.Memory) : Arm64.Memory := by
  classical
  exact ⟨fun p => (m.cells p).map fun (perm, byte) =>
    (perm.map fun q =>
      {q with
        r := q.r && decide (scope.protected p)
        w := q.w && decide (scope.exclusive p)
        x := q.x && decide (scope.protected p)}, byte)⟩

private theorem finish_restricted_read8 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (finishRestrictedMemory scope m).read8 p = m.read8 p := by
  cases h : m.cells p with
  | none => simp [Arm64.Memory.read8, finishRestrictedMemory, h]
  | some cell => cases cell; simp [Arm64.Memory.read8, finishRestrictedMemory, h]

private theorem finish_restricted_read64 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (finishRestrictedMemory scope m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, finish_restricted_read8]

private theorem finish_restricted_scoped (scope : BorrowScope) (m : Arm64.Memory) :
    ScopedPermissions scope (finishRestrictedMemory scope m) := by
  classical
  constructor
  · intro p read
    cases h : m.cells p with
    | none => simp [Arm64.Memory.perm, finishRestrictedMemory, h] at read
    | some cell =>
      obtain ⟨q, b⟩ := cell
      cases q <;> simp [Arm64.Memory.perm, finishRestrictedMemory, h, Arm64.Perm.rwx] at read
      exact read.2
  · intro p execute
    cases h : m.cells p with
    | none => simp [Arm64.Memory.perm, finishRestrictedMemory, h] at execute
    | some cell =>
      obtain ⟨q, b⟩ := cell
      cases q <;> simp [Arm64.Memory.perm, finishRestrictedMemory, h, Arm64.Perm.rwx] at execute
      exact execute.2
  · intro p write
    cases h : m.cells p with
    | none => simp [Arm64.Memory.perm, finishRestrictedMemory, h] at write
    | some cell =>
      obtain ⟨q, b⟩ := cell
      cases q <;> simp [Arm64.Memory.perm, finishRestrictedMemory, h, Arm64.Perm.rwx] at write
      exact write.1.2

private theorem finish_restricted_canRead {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : scope.protected p) (read : m.canRead p 1 = true) :
    (finishRestrictedMemory scope m).canRead p 1 = true := by
  classical
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at read ⊢
  refine ⟨?_, ?_⟩
  · have old := (allPerm_true_iff _ _ _ _).mp read.1 0 (by decide)
    rw [allPerm_true_iff]
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simp only [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at *
    cases h : m.cells p with
    | none => simp [Arm64.Memory.perm, h] at old
    | some cell =>
      obtain ⟨q, b⟩ := cell
      cases q <;> simpa [Arm64.Memory.perm, finishRestrictedMemory, h, Arm64.Perm.rwx, inside] using old
  · have old := read.2
    cases h : m.cells p with
    | none => simp [Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree, finishRestrictedMemory, h]
    | some cell =>
      obtain ⟨q, b⟩ := cell
      cases q <;> simpa [Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree, finishRestrictedMemory, h] using old

private theorem finish_restricted_canWrite {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : scope.exclusive p) (write : m.canWrite p 1 = true) :
    (finishRestrictedMemory scope m).canWrite p 1 = true := by
  classical
  have old := (allPerm_true_iff _ _ _ _).mp write 0 (by decide)
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  have eq : i = 0 := by omega
  subst i
  simp only [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at *
  cases h : m.cells p with
  | none => simp [Arm64.Memory.perm, h] at old
  | some cell =>
    obtain ⟨q, b⟩ := cell
    have readableScope : scope.protected p := .inr inside
    cases q <;> simpa [Arm64.Memory.perm, finishRestrictedMemory, h, Arm64.Perm.rwx, inside, readableScope] using old

private theorem finish_restricted_code {scope : BorrowScope} {m : Arm64.Memory} {p : Arm64.Program}
    (loaded : p.CodeLoaded m)
    (inside : ∀ j < p.code.length, scope.protected (p.base + BitVec.ofNat 64 j)) :
    p.CodeLoaded (finishRestrictedMemory scope m) := by
  classical
  obtain ⟨align, fit, code⟩ := codeLoaded_iff.mp loaded
  apply codeLoaded_iff.mpr
  refine ⟨align, fit, ?_⟩
  intro j hj
  let addr := p.base + BitVec.ofNat 64 j
  obtain ⟨byte, perm, lazy⟩ := code j hj
  refine ⟨(finish_restricted_read8 scope m addr).trans byte, ?_, ?_⟩
  · have held := inside j hj
    change m.perm addr = _ at perm
    change (finishRestrictedMemory scope m).perm addr = _
    cases h : m.cells addr with
    | none => simp [Arm64.Memory.perm, h] at perm
    | some cell =>
      obtain ⟨q, b⟩ := cell
      cases q with
      | none => simp [Arm64.Memory.perm, h] at perm
      | some q =>
        have noWrite : q.w = false := by
          have field := congrArg (fun m : Option Arm64.Perm => m.w) perm
          simpa [Arm64.Memory.perm, Arm64.Perm.rwx, Arm64.Perm.rx, h] using field
        have granted : decide (scope.protected addr) = true := decide_eq_true held
        simpa [Arm64.Memory.perm, finishRestrictedMemory, h, Arm64.Perm.rwx, granted, noWrite] using perm
  · change m.isLazyFree addr = false at lazy
    change (finishRestrictedMemory scope m).isLazyFree addr = false
    cases h : m.cells addr with
    | none => simp [Arm64.Memory.isLazyFree, finishRestrictedMemory, h]
    | some cell =>
      obtain ⟨q, b⟩ := cell
      cases q <;> simpa [Arm64.Memory.isLazyFree, finishRestrictedMemory, h] using lazy

theorem RoutineLocalSteps.finish_owned {p : Arm64.Program} {s out : Arm64.State}
    {obs : List InstructionObservation} (run : RoutineLocalSteps p s obs out) {scope : BorrowScope}
    (permissions : ScopedPermissions scope s.mem) (finished : out.status = .Running) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | nil => simp
  | @step i s out rest allowed live placed fetched tail ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | later
    · have executable := fetchMem_some_canExec p s.mem s.pc i fetched
      have running : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running := by
        cases tail with
        | nil => exact finished
        | step _ live => exact live
      have access := hmac_data_allowed i s allowed running
      refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
      · rintro addr (⟨j, width, rfl⟩ | ⟨a, member, read, j, width, rfl⟩)
        · exact permissions.execute _ ((allPerm_true_iff _ _ _ _).mp executable j width)
        · have allowed := access a member
          simp only [DataAccess.Allowed, read, Bool.false_eq_true, if_false, Arm64.Memory.canRead,
            Bool.and_eq_true] at allowed
          exact permissions.read _ ((allPerm_true_iff _ _ _ _).mp allowed.1 j width)
      · rintro addr ⟨a, member, write, j, width, rfl⟩
        have allowed := access a member
        simp only [DataAccess.Allowed, write, if_true] at allowed
        exact permissions.write _ ((allPerm_true_iff _ _ _ _).mp allowed j width)
    · exact ih (permissions.transport (hmac_permissions_preserved _ _ allowed)) finished e later


theorem profile_finish_restricted_caller {fast os base s inner key extent authority}
    (g : ProfileFinishCaller fast os base s inner key extent authority) :
    let scope := profileFinishScope fast os base s extent
    let viewed := s.setMem (finishRestrictedMemory scope s.mem)
    ProfileFinishCaller fast os base viewed inner key extent authority ∧
      ScopedPermissions scope viewed.mem := by
  intro scope viewed
  have typed : EncodedByteList viewed.mem (viewed.readReg64 .x0) inner := by
    change EncodedByteList (finishRestrictedMemory scope s.mem) (s.readReg64 .x0) inner
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [finish_restricted_read64]; exact g.typed.size
    · rw [finish_restricted_read64]; exact g.typed.offset
    · rw [finish_restricted_read64]; exact g.typed.count
    · intro i; rw [finish_restricted_read8]; exact g.typed.bytes i
  have helper : (programAt (armFinish os fast) base).CodeLoaded viewed.mem := by
    apply finish_restricted_code g.loaded
    intro j hj
    have size : j < (profileFinishText fast os base).bytes := hj
    have hit := caller_region_contains_offset (profileFinishText fast os base) g.helperValid j size
    exact .inl (.inr (.inr (.inl hit)))
  have sha : (finishSHAProgram fast (armSHATarget os fast base)).CodeLoaded viewed.mem := by
    apply finish_restricted_code g.shaLoaded
    intro j hj
    have code (fast : Bool) (p : Addr) (valid : (finishSHAImage fast p).Valid)
        (j : Nat) (hj : j < (finishSHAProgram fast p).code.length) :
        (finishSHAImage fast p).Contains ((finishSHAProgram fast p).base + BitVec.ofNat 64 j) := by
      cases fast
      · exact caller_region_contains_offset _ valid j (Nat.lt_of_lt_of_le hj (by change (program p).code.length ≤ 896; rfl))
      · exact caller_region_contains_offset _ valid j hj
    exact .inl (.inr (.inr (.inr (code fast _ g.imageValid j hj))))
  refine ⟨{
    layout := g.layout
    accessible := g.accessible
    sizeBound := g.sizeBound
    lengthBound := g.lengthBound
    typed := typed
    keyAt := ?_
    pc := g.pc
    live := g.live
    loaded := helper
    shaLoaded := sha
    available := g.available
    aligned := g.aligned
    inputAligned := g.inputAligned
    keyAligned := g.keyAligned
    outputAligned := g.outputAligned
    inputValid := g.inputValid
    keyValid := g.keyValid
    macValid := g.macValid
    imageValid := g.imageValid
    helperValid := g.helperValid
    stackInput := g.stackInput
    stackKey := g.stackKey
    stackMac := g.stackMac
    stackImage := g.stackImage
    stackHelper := g.stackHelper
    macInput := g.macInput
    macKey := g.macKey
    macImage := g.macImage
    macHelper := g.macHelper
    inputRead := ?_
    keyRead := ?_
    macWrite := ?_
    stackRead := ?_
    stackWrite := ?_
    shaRead := ?_
    helperExecute := g.helperExecute
    shaExecute := g.shaExecute
  }, finish_restricted_scoped scope s.mem⟩
  · intro i
    change (finishRestrictedMemory scope s.mem).read8 _ = _
    rw [finish_restricted_read8]
    exact g.keyAt i
  · exact fun p h => ⟨(g.inputRead p h).1, finish_restricted_canRead (.inl (.inl h)) (g.inputRead p h).2⟩
  · exact fun p h => ⟨(g.keyRead p h).1, finish_restricted_canRead (.inl (.inr (.inl h))) (g.keyRead p h).2⟩
  · exact fun p h => ⟨(g.macWrite p h).1, finish_restricted_canWrite (.inr h) (g.macWrite p h).2⟩
  · exact fun p h => ⟨(g.stackRead p h).1, finish_restricted_canRead (.inr (.inl h)) (g.stackRead p h).2⟩
  · exact fun p h => ⟨(g.stackWrite p h).1, finish_restricted_canWrite (.inl h) (g.stackWrite p h).2⟩
  · exact fun p h => ⟨(g.shaRead p h).1, finish_restricted_canRead (.inl (.inr (.inr (.inr h)))) (g.shaRead p h).2⟩

theorem RoutineLocalSteps.finish_scoped {p : Arm64.Program} {s out : Arm64.State}
    {obs : List InstructionObservation} (run : RoutineLocalSteps p s obs out) {scope : BorrowScope}
    (permissions : ScopedPermissions scope s.mem) : ScopedPermissions scope out.mem := by
  induction run with
  | nil => exact permissions
  | step allowed _ _ _ _ ih => exact ih (permissions.transport (hmac_permissions_preserved _ _ allowed))

theorem FinishSHAResult.finish_scoped {fast : Bool} {base : Addr} {s out : State} {input extent authority scope}
    (run : FinishSHAResult fast s out input)
    (grant : FinishNestedAuthority fast base s.cpu extent authority scope)
    (permissions : ScopedPermissions scope s.cpu.mem)
    (stackValid : (⟨finishSHAStart fast s.cpu, finishSHALower fast⟩ : Region).Valid)
    (outValid : (callerOutput s.cpu).Valid) : ScopedPermissions scope out.cpu.mem := by
  have same (p : Addr) (outside : ¬ scope.exclusive p) :
      out.cpu.mem.perm p = s.cpu.mem.perm p := by
    have cell := run.frame p
      (caller_outside_delta _ stackValid p (fun h => outside (grant.stackRead p h).2))
      (caller_outside_delta _ outValid p (fun h => outside (grant.output p h).2))
    simp only [Arm64.Memory.perm, cell]
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    by_cases owned : scope.exclusive p
    · exact .inr owned
    · rw [same p owned] at h
      exact permissions.read p h
  · intro p h
    by_cases owned : scope.exclusive p
    · exact .inr owned
    · rw [same p owned] at h
      exact permissions.execute p h
  · intro p h
    by_cases owned : scope.exclusive p
    · exact owned
    · rw [same p owned] at h
      exact permissions.write p h

end Crypto.HMACSHA256.ARM64
