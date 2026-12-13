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

/-- The replay starts in the original physical state. Restricting the cells
is used solely to derive the protected footprint of a serial witness. -/
theorem native_borrowed_replay {base s message extent authority}
    (entry : CallerEntry base s message extent authority) (fpcr : BitVec 32)
    (env : Environment (callMemory base s extent).scope.protected) (tick : Nat) :
    ∃ result events, runScheduled base env events.length tick s = some (result, events) ∧
      Footprint (callMemory base s extent).scope.protected events ∧
      ∃ serial,
        NativeResult (s.setMem (restrictCells (callMemory base s extent).scope.protected s.mem))
          serial message.bytes ∧
        CPUProjection serial = CPUProjection result ∧
        SameCellsOn (callMemory base s extent).scope.protected serial.mem result.mem := by
  let P := (callMemory base s extent).scope.protected
  let initial := s.setMem (restrictCells P s.mem)
  let wrapped : Crypto.ARM64.CallFrame.State := ⟨initial, fpcr⟩
  obtain ⟨serial,events,run,trace,result,fp,frame,spec⟩ :=
    native_typed_first_return (s := wrapped) entry.restrict
  have scope : Footprint P events :=
    trace.footprint_of_permissions result.live (fun p hp => restrict_denies hp)
  obtain ⟨out,path,cpu,cells⟩ := trace.run_scheduled scope env tick s rfl (fun p hp => restrict_keeps hp)
  exact ⟨out,events,path,scope,serial.cpu,result,cpu,cells⟩

end Crypto.ARM64.SHA
