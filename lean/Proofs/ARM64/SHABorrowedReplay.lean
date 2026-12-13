import Proofs.ARM64.SHAScheduled
import Proofs.ARM64.SHACaller

namespace Crypto.ARM64.SHA

open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (CPUProjection SameCellsOn codeLoaded_iff caller_region_contains_offset
  canRead_cells_eq canWrite_cells_eq)

noncomputable def restrictCells (P : Address → Prop) (m : Arm64.Memory) : Arm64.Memory :=
  ⟨fun p => open Classical in if P p then m.cells p else none⟩

private theorem restrict_keeps {P : Address → Prop} {m : Arm64.Memory} {p : Address} (hp : P p) :
    (restrictCells P m).cells p = m.cells p := by
  classical
  simp [restrictCells, hp]

private theorem restrict_denies {P : Address → Prop} {m : Arm64.Memory} {p : Address} (hp : ¬ P p) :
    (restrictCells P m).perm p = none := by
  classical
  simp [restrictCells, Arm64.Memory.perm, hp]

set_option maxRecDepth 16384 in
private theorem CallerEntry.restrict {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    let M := callMemory base s extent
    CallerEntry base (s.setMem (restrictCells M.scope.protected s.mem)) message extent authority := by
  let M := callMemory base s extent
  let m := restrictCells M.scope.protected s.mem
  have keep (p : Address) (hp : M.scope.protected p) : m.cells p = s.mem.cells p := restrict_keeps hp
  refine ⟨entry.memory, entry.encoded.preserved entry.memory.layout entry.memory.extent
      entry.memory.inputValid (fun p hp => keep p (.inl (.inl hp))),
    entry.length, entry.stackAligned, entry.stackAvailable, ?_, entry.entry, entry.running, ?_, ?_, entry.execute⟩
  · obtain ⟨aligned,bound,loaded⟩ := codeLoaded_iff.mp entry.loaded
    refine codeLoaded_iff.mpr ⟨aligned,bound,fun j hj => ?_⟩
    have cells : (restrictCells (callMemory base s extent).scope.protected s.mem).cells ((program base).base + BitVec.ofNat 64 j) = s.mem.cells ((program base).base + BitVec.ofNat 64 j) := keep _ (.inl (.inr (caller_region_contains_offset _ entry.memory.imageValid j (by exact hj))))
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Crypto.ARM64.Imported.locality_mem_setMem, cells] using loaded j hj
  · intro p hp grant
    have inside : M.scope.protected p := by
      rcases hp with h | h | h | h
      · exact .inl (.inl (entry.memory.header_inside h))
      · exact .inl (.inl (entry.memory.payload_inside h))
      · exact .inr (.inr h)
      · exact .inl (.inr h)
    change m.canRead p 1 = true
    rw [canRead_cells_eq m s.mem p 1 (fun j hj => by
      have : j = 0 := by omega
      simpa [this] using keep p inside)]
    exact entry.readValid p hp grant
  · intro p hp grant
    change m.canWrite p 1 = true
    rw [canWrite_cells_eq m s.mem p 1 (fun j hj => by
      have : j = 0 := by omega
      simpa [this] using keep p (.inr hp))]
    exact entry.writeValid p hp grant

/-- One concrete serial witness determines the fetched trace for every
permitted sequence of resumed states. Each resumed execution starts in the
original machine state and preserves the witness's final protected cells. -/
theorem native_borrowed_all_schedules {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    let P := (callMemory base s extent).scope.protected
    ∃ events serial,
      Footprint P events ∧
      NativeResult (s.setMem (restrictCells P s.mem)) serial message.bytes ∧
      ∀ (env : Environment P) (tick : Nat), ∃ result,
        runScheduled base env events.length tick s = some (result, events) ∧
        CPUProjection serial = CPUProjection result ∧ SameCellsOn P serial.mem result.mem := by
  let P := (callMemory base s extent).scope.protected
  let initial := s.setMem (restrictCells P s.mem)
  let wrapped : Crypto.ARM64.CallFrame.State := ⟨initial, 0⟩
  obtain ⟨serial,events,run,trace,result,fp,frame,spec⟩ :=
    native_typed_first_return (s := wrapped) entry.restrict
  have scope : Footprint P events :=
    trace.footprint_of_permissions result.live (fun p hp => restrict_denies hp)
  refine ⟨events,serial.cpu,scope,result,fun env tick => ?_⟩
  exact trace.run_scheduled scope env tick s rfl (fun p hp => restrict_keeps hp)

/-- The replay starts in the original physical state. Restricting the cells
is used solely to derive the protected footprint of a serial witness. -/
theorem native_borrowed_replay {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (callMemory base s extent).scope.protected) (tick : Nat) :
    ∃ result events, runScheduled base env events.length tick s = some (result, events) ∧
      Footprint (callMemory base s extent).scope.protected events ∧
      ∃ serial,
        NativeResult (s.setMem (restrictCells (callMemory base s extent).scope.protected s.mem))
          serial message.bytes ∧
        CPUProjection serial = CPUProjection result ∧
        SameCellsOn (callMemory base s extent).scope.protected serial.mem result.mem := by
  obtain ⟨events,serial,within,computed,schedules⟩ := native_borrowed_all_schedules entry
  obtain ⟨result,path,cpu,cells⟩ := schedules env tick
  exact ⟨result,events,path,within,serial,computed,cpu,cells⟩

theorem native_borrowed_scheduled_digest {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (callMemory base s extent).scope.protected) (tick : Nat) :
    ∃ out events,
      runScheduled base env events.length tick s = some (out, events) ∧
      Footprint (callMemory base s extent).scope.protected events ∧
      out.pc = s.readReg64 .x30 ∧ out.status = .Running ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = 0 ∧ out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0 ∧
      Crypto.ARM64.Imported.memoryBytes32 out.mem (s.readReg64 .x1) =
        (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes).map UInt8.toBitVec ∧
      EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes) =
        EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes := by
  obtain ⟨out,events,path,within,serial,result,cpu,cells⟩ := native_borrowed_replay entry env tick
  have pc : serial.pc = out.pc := by have h := congrArg Arm64.State.pc cpu; exact h
  have live : serial.status = out.status := by have h := congrArg Arm64.State.status cpu; exact h
  have sp : serial.sp = out.sp := by have h := congrArg Arm64.State.sp cpu; exact h
  have ret : serial.readReg64 .x0 = out.readReg64 .x0 := congrArg (fun s => s.readReg64 .x0) cpu
  have fpsr : serial.fpsr = out.fpsr := by have h := congrArg Arm64.State.fpsr cpu; exact h
  have tls : serial.tpidrEl0 = out.tpidrEl0 := by have h := congrArg Arm64.State.tpidrEl0 cpu; exact h
  refine ⟨out,events,path,within,pc.symm.trans result.pc,live.symm.trans result.live,
    sp.symm.trans result.stack,ret.symm.trans result.status,fpsr.symm.trans result.fpStatus,
    tls.symm.trans result.threadPointer,?_,EthLib.Cryptography.Hash.Sha256.hash32_eq_spec _ entry.length⟩
  have eq : Crypto.ARM64.Imported.memoryBytes32 serial.mem (s.readReg64 .x1) =
      Crypto.ARM64.Imported.memoryBytes32 out.mem (s.readReg64 .x1) := by
    apply Vector.ext
    intro i hi
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Arm64.Memory.read8]
    have same := cells _ (.inr (.inl (caller_region_contains_offset _ entry.memory.digestValid i hi)))
    change serial.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 i) = out.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 i) at same
    rw [same]
  exact eq.symm.trans result.digest

end Crypto.ARM64.SHA
