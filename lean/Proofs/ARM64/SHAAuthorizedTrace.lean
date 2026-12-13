import Proofs.ARM64.SHABorrowedReplay

namespace Crypto.ARM64.SHA

open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (DataAccess codeLoaded_iff caller_region_contains_offset)
open Crypto.Keccak256 (CallMemory)

private noncomputable def directionalMemory (memory : CallMemory) (message : Crypto.Reference.ByteList)
    (original : Arm64.Memory) : Arm64.Memory := by
  classical
  exact Arm64.Memory.ofFn original.read8 fun p =>
    some ⟨decide (memory.reads message p),decide (memory.scope.exclusive p),decide (memory.image.Contains p),false,true⟩

private theorem directional_byte (memory : CallMemory) (message : Crypto.Reference.ByteList)
    (original : Arm64.Memory) (p : Address) :
    (directionalMemory memory message original).read8 p = original.read8 p := rfl

private theorem directional_word (memory : CallMemory) (message : Crypto.Reference.ByteList)
    (original : Arm64.Memory) (p : Address) :
    (directionalMemory memory message original).read64 p = original.read64 p := by
  simp only [Arm64.Memory.read64,directional_byte]

private theorem directional_image {memory : CallMemory} {message : Crypto.Reference.ByteList}
    {authority : Crypto.Baseline.Authority} (valid : memory.Valid message authority)
    {p : Address} (inImage : memory.image.Contains p) : ¬ memory.scope.exclusive p := by
  intro h
  rcases h with inDigest | inFrame
  · exact valid.digestImage p ⟨inDigest,inImage⟩
  · exact valid.frameImage p ⟨inFrame,inImage⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem directional_entry {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    CallerEntry base (s.setMem (directionalMemory (callMemory base s extent) message s.mem)) message extent authority := by
  classical
  let memory := callMemory base s extent
  let m := directionalMemory memory message s.mem
  have loaded : (program base).CodeLoaded m := by
    obtain ⟨aligned,bound,bytes⟩ := codeLoaded_iff.mp entry.loaded
    refine codeLoaded_iff.mpr ⟨aligned,bound,fun j hj => ?_⟩
    have inside := caller_region_contains_offset _ entry.memory.imageValid j (show j < 960 from hj)
    have read : memory.reads message (base + BitVec.ofNat 64 j) := .inr (.inr (.inr inside))
    have notWrite : ¬ memory.scope.exclusive (base + BitVec.ofNat 64 j) := directional_image entry.memory inside
    refine ⟨(directional_byte _ _ _ _).trans (bytes j hj).1,?_,rfl⟩
    change some (Arm64.Perm.rwx ⟨decide (memory.reads message (base + BitVec.ofNat 64 j)),
      decide (memory.scope.exclusive (base + BitVec.ofNat 64 j)),decide (memory.image.Contains (base + BitVec.ofNat 64 j)),false,true⟩) = _
    simp [read,notWrite,show memory.image.Contains (base + BitVec.ofNat 64 j) from inside,Arm64.Perm.rwx,Arm64.Perm.rx]
  have encoding : Crypto.HMACSHA256.EncodedByteList m (s.readReg64 .x0) message := by
    refine ⟨(directional_word _ _ _ _).trans entry.encoded.size,
      (directional_word _ _ _ _).trans entry.encoded.offset,
      (directional_word _ _ _ _).trans entry.encoded.count,fun i => (directional_byte _ _ _ _).trans (entry.encoded.bytes i)⟩
  refine ⟨entry.memory,encoding,entry.length,entry.stackAligned,entry.stackAvailable,loaded,entry.entry,
    entry.running,?_,?_,entry.execute⟩
  · intro p h _
    change ((m.perm p).r && true) && (!m.isLazyFree p && true) = true
    simp [m,directionalMemory,Arm64.Memory.ofFn,Arm64.Memory.perm,Arm64.Memory.isLazyFree,Arm64.Perm.rwx,
      show memory.reads message p from h]
  · intro p h _
    have out := fun hi => directional_image entry.memory (p := p) hi h
    change ((m.perm p).w && !(m.perm p).x) && true = true
    simp [m,directionalMemory,Arm64.Memory.ofFn,Arm64.Memory.perm,Arm64.Perm.rwx,
      show memory.scope.exclusive p from h,show ¬ memory.image.Contains p from out]

private theorem directional_witness {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    ∃ events out, ObservedSteps base s out events true ∧
      DirectionalFootprint (callMemory base s extent).image.Contains
        ((callMemory base s extent).reads message) (callMemory base s extent).scope.exclusive events := by
  classical
  let memory := callMemory base s extent
  let m := directionalMemory memory message s.mem
  have paired : PublicInputs s (s.setMem m) := ⟨rfl,rfl,rfl,(directional_word _ _ _ _).symm,rfl⟩
  obtain ⟨out,other,⟨events,left,right⟩,_,result⟩ :=
    native_paired entry.native (directional_entry entry).native paired rfl
  refine ⟨events,out,left,right.directional_of_permissions result.live ?_ ?_ ?_⟩
  · intro p grant
    change decide (memory.image.Contains p) = true at grant
    exact of_decide_eq_true grant
  · intro p grant
    change decide (memory.reads message p) = true at grant
    exact of_decide_eq_true grant
  · intro p grant
    change (decide (memory.scope.exclusive p) && !decide (memory.image.Contains p)) = true at grant
    exact of_decide_eq_true (((Bool.and_eq_true _ _).mp grant).1)

theorem native_directional_trace {base s out message extent authority events}
    (entry : CallerEntry base s message extent authority)
    (trace : ObservedSteps base s out events true) :
    DirectionalFootprint (callMemory base s extent).image.Contains
      ((callMemory base s extent).reads message) (callMemory base s extent).scope.exclusive events := by
  obtain ⟨actual,result,ran,within⟩ := directional_witness entry
  rw [(trace.first_return_unique ran).2]
  exact within

private theorem protected_directional_trace {base s message extent authority out events}
    (entry : CallerEntry base s message extent authority)
    (trace : ObservedSteps base (s.setMem (restrictCells (accessedBytes base s message extent) s.mem)) out events true) :
    DirectionalFootprint (callMemory base s extent).image.Contains
      ((callMemory base s extent).reads message) (callMemory base s extent).scope.exclusive events := by
  have same : PublicInputs s (s.setMem (restrictCells (accessedBytes base s message extent) s.mem)) :=
    ⟨rfl,rfl,rfl,(restricted_offset entry).symm,rfl⟩
  obtain ⟨a,b,⟨seen,l,r⟩,_,_⟩ := native_paired entry.native entry.restrict same rfl
  rw [(trace.first_return_unique r).2]
  exact native_directional_trace entry l

def Event.report (e : Event) : Crypto.Baseline.AccessEvent where
  reads p := (∃ j, j < 4 ∧ p = e.observation.pc + BitVec.ofNat 64 j) ∨
    (∃ a ∈ e.observation.accesses, a.write = false ∧ ∃ j, j < a.bytes ∧ p = a.address + BitVec.ofNat 64 j)
  writes p := ∃ a ∈ e.observation.accesses, a.write = true ∧ ∃ j, j < a.bytes ∧ p = a.address + BitVec.ofNat 64 j
  releases _ := False
  changesProtection _ := False

theorem directional_call_access {base s message extent authority events}
    (entry : CallerEntry base s message extent authority)
    (within : DirectionalFootprint (callMemory base s extent).image.Contains
      ((callMemory base s extent).reads message) (callMemory base s extent).scope.exclusive events)
    {e : Event} (member : e ∈ events) :
    Crypto.Baseline.CallAccess (callMemory base s extent).scope e.report := by
  have footprint := within e member
  refine ⟨?_,?_,fun _ h => h,fun _ h => h⟩
  · intro p h
    rcases h with ⟨j,hj,rfl⟩ | ⟨a,ha,read,j,hj,rfl⟩
    · exact .inl (.inr (footprint.1 j hj))
    · exact entry.memory.read_protected (by simpa [read] using footprint.2 a ha j hj)
  · intro p h
    obtain ⟨a,ha,write,j,hj,rfl⟩ := h
    simpa [write] using footprint.2 a ha j hj

theorem native_schedule_authorized {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (accessedBytes base s message extent)) (tick : Nat) :
    ∃ out events, runScheduled base env events.length tick s = some (out,events) ∧
      DirectionalFootprint (callMemory base s extent).image.Contains
        ((callMemory base s extent).reads message) (callMemory base s extent).scope.exclusive events ∧
      (∀ e ∈ events, ∀ j < 4, authority.executable (e.observation.pc + BitVec.ofNat 64 j)) ∧
      (∀ e ∈ events, ∀ a ∈ e.observation.accesses,
        a.WithinFootprint authority.readable authority.writable) ∧
      (∀ e ∈ events, Crypto.Baseline.CallAccess (callMemory base s extent).scope e.report) := by
  obtain ⟨events,serial,_,trace,_,schedules⟩ := native_borrowed_all_schedules entry
  obtain ⟨out,path,_,_⟩ := schedules env tick s rfl (fun _ _ => rfl)
  have within := protected_directional_trace entry trace
  refine ⟨out,events,path,within,fun e he j hj => entry.execute _ ((within e he).1 j hj),?_,
    fun _ h => directional_call_access entry within h⟩
  intro e he a ha j hj
  have hit := (within e he).2 a ha j hj
  let addr := a.address + BitVec.ofNat 64 j
  by_cases store : a.write = true <;> simp only [store,if_pos,if_neg] at hit ⊢
  · rcases hit with hd | hf
    · exact entry.memory.digestWrite addr hd
    · exact entry.memory.frameWrite addr hf
  · rcases hit with hd | hp | hf | hi
    · exact entry.memory.inputRead addr (entry.memory.header_inside hd)
    · exact entry.memory.inputRead addr (entry.memory.payload_inside hp)
    · exact entry.memory.frameRead addr hf
    · exact entry.memory.imageRead addr hi

theorem report_race_free {base s extent e environment}
    (call : Crypto.Baseline.CallAccess (callMemory base s extent).scope (Event.report e))
    (outside : Crypto.Baseline.EnvironmentAccess (callMemory base s extent).scope environment) :
    ¬ Crypto.Baseline.DataRace (Event.report e) environment :=
  Crypto.Baseline.borrow_accesses_race_free _ _ _ call outside

end Crypto.ARM64.SHA
