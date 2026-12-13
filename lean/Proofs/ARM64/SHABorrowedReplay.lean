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

def accessedBytes (base : Address) (s : Arm64.State) (message : Crypto.Reference.ByteList)
    (extent : Nat) (p : Address) : Prop :=
  (callMemory base s extent).reads message p ∨ (callMemory base s extent).scope.exclusive p

set_option maxRecDepth 16384 in
theorem CallerEntry.restrict {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    NativeEntry base (s.setMem (restrictCells (accessedBytes base s message extent) s.mem)) message.bytes := by
  let M := callMemory base s extent
  let P := accessedBytes base s message extent
  let m := restrictCells P s.mem
  let t := s.setMem m
  have org := entry.native
  have keep (p : Address) (hp : P p) : m.cells p = s.mem.cells p := restrict_keeps hp
  have atByte (r : Crypto.Baseline.Region) (valid : r.Valid) (inside : ∀ p, r.Contains p → P p)
      (i n : Nat) (fit : i+n ≤ r.bytes) :
      Crypto.ARM64.Imported.CellsOnRange m s.mem (r.base + BitVec.ofNat 64 i) n := by
    intro j hj
    apply keep
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inside _ (caller_region_contains_offset r valid _ (by omega))
  have header (j n : Nat) (h : j+n ≤ 16) := atByte M.header entry.memory.header_valid
    (fun _ hp => Or.inl (Or.inl hp)) j n h
  have first : Crypto.ARM64.Imported.CellsOnRange m s.mem (s.readReg64 .x0 + 8) 8 := by
    simpa only [BitVec.add_zero] using header 0 8 (by decide)
  have second : Crypto.ARM64.Imported.CellsOnRange m s.mem (s.readReg64 .x0 + 16) 8 := by
    have h := header 8 8 (by decide)
    change Crypto.ARM64.Imported.CellsOnRange m s.mem ((s.readReg64 .x0 + 8#64) + 8#64) 8 at h
    simpa only [BitVec.add_assoc] using h
  have offset : payloadAddress t = payloadAddress s := by
    unfold payloadAddress
    have eq := Crypto.HMACSHA256.ARM64.read64_eq_of_cells (m := m) (n := s.mem) _ (fun j => first j.val j.isLt)
    change s.readReg64 .x0 + m.read64 (s.readReg64 .x0 + 8) = _
    rw [eq]
  have payload : (M.payload message).base = payloadAddress s := by
    change s.readReg64 .x0 + BitVec.ofNat 64 message.offset = _
    change s.readReg64 .x0 + BitVec.ofNat 64 message.offset =
      s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8#64)
    rw [entry.encoded.offset]
  have reads (j n : Nat) (h : j+n ≤ message.bytes.size) :
      Crypto.ARM64.Imported.CellsOnRange m s.mem (payloadAddress s + BitVec.ofNat 64 j) n := by
    rw [← payload]
    exact atByte _ entry.memory.payload_valid (fun _ hp => .inl (.inr (.inl hp))) j n h
  have frame (j n : Nat) (h : j+n ≤ 128) :
      Crypto.ARM64.Imported.CellsOnRange m s.mem (stackBuffer s + BitVec.ofNat 64 j) n :=
    atByte _ entry.memory.frameValid (fun _ hp => .inr (.inr hp)) j n h
  refine ⟨?_,org.live,org.pc,org.bound,?_,?_,?_,org.stackAligned,org.codeFrame,?_,?_,?_,?_,
    ?_,?_,?_,org.codeOutput⟩
  · obtain ⟨aligned,bound,loaded⟩ := codeLoaded_iff.mp org.code
    refine codeLoaded_iff.mpr ⟨aligned,bound,fun j hj => ?_⟩
    have cells : m.cells ((program base).base + BitVec.ofNat 64 j) = s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      keep _ (.inl (.inr (.inr (.inr (caller_region_contains_offset _ entry.memory.imageValid j (by exact hj))))))
    change m.read8 _ = _ ∧ m.perm _ = _ ∧ m.isLazyFree _ = _
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cells] using loaded j hj
  · exact (canRead_cells_eq m s.mem _ _ first).trans org.offsetRead
  · exact (canRead_cells_eq m s.mem _ _ second).trans org.lengthRead
  · exact (Crypto.HMACSHA256.ARM64.read64_eq_of_cells (m := m) (n := s.mem) _ (fun j => second j.val j.isLt)).trans org.size
  · intro i
    rw [offset]
    exact org.inputFrame i
  · intro i
    rw [offset]
    have same := reads i.val 1 i.isLt 0 (by decide)
    change m.cells ((payloadAddress s + BitVec.ofNat 64 i.val) + BitVec.ofNat 64 0) = _ at same
    change m.read8 (payloadAddress s + BitVec.ofNat 64 i.val) = _
    simpa only [Arm64.Memory.read8, BitVec.add_zero] using
      (show m.read8 (payloadAddress s + BitVec.ofNat 64 i.val + 0#64) = _ by
        unfold Arm64.Memory.read8
        rw [same, BitVec.add_zero]
        exact org.input i)
  · intro i
    rw [offset]
    exact (canRead_cells_eq m s.mem _ _ (reads i.val 1 i.isLt)).trans (org.tailReads i)
  · intro j hj
    rw [offset]
    exact (canRead_cells_eq m s.mem _ _ (reads (64*j) 64 (by omega))).trans (org.fullReads j hj)
  · intro j n hj
    exact (canWrite_cells_eq m s.mem _ _ (frame j n hj)).trans (org.stackWrites j n hj)
  · intro j hj
    have bound := (Crypto.ARM64.Imported.paddingBlockCount_bounds message.bytes).2
    exact (canRead_cells_eq m s.mem _ _ (frame (64*j) 64 (by omega))).trans (org.stackReads j hj)
  · have out := atByte _ entry.memory.digestValid (fun _ hp => Or.inr (Or.inl hp)) 0 32 (by exact Nat.le_refl 32)
    have same : Crypto.ARM64.Imported.CellsOnRange m s.mem (s.readReg64 .x1) 32 := by
      simpa only [BitVec.add_zero] using out
    exact (canWrite_cells_eq m s.mem _ _ same).trans org.output

/-- One concrete serial witness determines the fetched trace for every
permitted sequence of resumed states. Each resumed execution starts in the
original machine state and preserves the witness's final protected cells. -/
theorem native_borrowed_all_schedules {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    let P := accessedBytes base s message extent
    ∃ events serial,
      Footprint P events ∧
      ObservedSteps base (s.setMem (restrictCells P s.mem)) serial events true ∧
      NativeResult (s.setMem (restrictCells P s.mem)) serial message.bytes ∧
      ∀ (env : Environment P) (tick : Nat) (initial : Arm64.State),
        CPUProjection s = CPUProjection initial → SameCellsOn P s.mem initial.mem →
        ∃ result, runScheduled base env events.length tick initial = some (result, events) ∧
          CPUProjection serial = CPUProjection result ∧ SameCellsOn P serial.mem result.mem := by
  let P := accessedBytes base s message extent
  let view := s.setMem (restrictCells P s.mem)
  let wrapped : Crypto.ARM64.CallFrame.State := ⟨view, 0⟩
  obtain ⟨serial,events,_,trace,result,_,_⟩ :=
    native_framed_first_return base wrapped message.bytes entry.restrict
  have scope : Footprint P events :=
    trace.footprint_of_permissions result.live (fun p hp => restrict_denies hp)
  refine ⟨events,serial.cpu,scope,trace,result,fun env tick initial cpu cells => ?_⟩
  exact trace.run_scheduled scope env tick initial cpu (fun p hp => (restrict_keeps hp).trans (cells p hp))

/-- The replay starts in the original physical state. Restricting the cells
is used solely to derive the protected footprint of a serial witness. -/
theorem native_borrowed_replay {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (accessedBytes base s message extent)) (tick : Nat) :
    ∃ result events, runScheduled base env events.length tick s = some (result, events) ∧
      Footprint (accessedBytes base s message extent) events ∧
      ∃ serial,
        NativeResult (s.setMem (restrictCells (accessedBytes base s message extent) s.mem))
          serial message.bytes ∧
        CPUProjection serial = CPUProjection result ∧
        SameCellsOn (accessedBytes base s message extent) serial.mem result.mem := by
  obtain ⟨events,serial,within,_,computed,schedules⟩ := native_borrowed_all_schedules entry
  obtain ⟨result,path,cpu,cells⟩ := schedules env tick s rfl (fun _ _ => rfl)
  exact ⟨result,events,path,within,serial,computed,cpu,cells⟩

theorem native_borrowed_scheduled_digest {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (env : Environment (accessedBytes base s message extent)) (tick : Nat) :
    ∃ out events,
      runScheduled base env events.length tick s = some (out, events) ∧
      Footprint (accessedBytes base s message extent) events ∧
      out.pc = s.readReg64 .x30 ∧ out.status = .Running ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = 0 ∧ out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0 ∧
      Crypto.ARM64.Imported.nonvolatile out = Crypto.ARM64.Imported.nonvolatile s ∧
      PreservedVectors s out ∧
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
  have saved : Crypto.ARM64.Imported.nonvolatile serial = Crypto.ARM64.Imported.nonvolatile out := by
    have h := congrArg Crypto.ARM64.Imported.nonvolatile cpu
    exact h
  have vectors : PreservedVectors s out := by
    intro r low high
    have h := congrArg (fun c : Arm64.State => c.readVReg128 r) cpu
    have eq : serial.readVReg128 r = out.readVReg128 r := h
    exact eq.symm.trans (result.vectors r low high)
  refine ⟨out,events,path,within,pc.symm.trans result.pc,live.symm.trans result.live,
    sp.symm.trans result.stack,ret.symm.trans result.status,fpsr.symm.trans result.fpStatus,
    tls.symm.trans result.threadPointer,saved.symm.trans result.saved,vectors,?_,EthLib.Cryptography.Hash.Sha256.hash32_eq_spec _ entry.length⟩
  have eq : Crypto.ARM64.Imported.memoryBytes32 serial.mem (s.readReg64 .x1) =
      Crypto.ARM64.Imported.memoryBytes32 out.mem (s.readReg64 .x1) := by
    apply Vector.ext
    intro i hi
    simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn, Arm64.Memory.read8]
    have same := cells _ (.inr (.inl (caller_region_contains_offset _ entry.memory.digestValid i hi)))
    change serial.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 i) = out.mem.cells (s.readReg64 .x1 + BitVec.ofNat 64 i) at same
    rw [same]
  exact eq.symm.trans result.digest

def runScheduledFramed (base : Address) {P} (env : Environment P) (fuel tick : Nat)
    (s : Crypto.ARM64.CallFrame.State) : Option (Crypto.ARM64.CallFrame.State × List Event) :=
  (runScheduled base env fuel tick s.cpu).map fun (out, events) => (⟨out, s.fpcr⟩, events)

theorem native_borrowed_scheduled_framed {base message extent authority}
    (s : Crypto.ARM64.CallFrame.State) (entry : CallerEntry base s.cpu message extent authority)
    (env : Environment (accessedBytes base s.cpu message extent)) (tick : Nat) :
    ∃ out events, runScheduledFramed base env events.length tick s = some (out,events) ∧
      Footprint (accessedBytes base s.cpu message extent) events ∧
      out.fpcr = s.fpcr ∧ out.cpu.fpsr = s.cpu.fpsr ∧ out.cpu.tpidrEl0 = s.cpu.tpidrEl0 ∧
      Crypto.ARM64.Imported.nonvolatile out.cpu = Crypto.ARM64.Imported.nonvolatile s.cpu ∧
      PreservedVectors s.cpu out.cpu ∧
      out.cpu.pc = s.cpu.readReg64 .x30 ∧ out.cpu.status = .Running ∧ out.cpu.sp = s.cpu.sp ∧
      out.cpu.readReg64 .x0 = 0 ∧
      Crypto.ARM64.Imported.memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x1) =
        (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes).map UInt8.toBitVec ∧
      EthLib.Base.packBytes (EthLib.Cryptography.Hash.Sha256.hash32 message.bytes) =
        EthLib.Cryptography.Hash.Sha256.Spec.hash message.bytes := by
  obtain ⟨out,events,run,within,pc,live,sp,status,fpsr,tls,saved,vectors,digest,spec⟩ :=
    native_borrowed_scheduled_digest entry env tick
  exact ⟨⟨out,s.fpcr⟩,events,by simp only [runScheduledFramed,run,Option.map_some],within,rfl,
    fpsr,tls,saved,vectors,pc,live,sp,status,digest,spec⟩

/-- The exact first-return observations ignore every initial byte outside
the used header and payload, image, frame, and digest. -/
theorem native_trace_outside_used_bytes {base s message extent authority}
    (entry : CallerEntry base s message extent authority)
    (other : Arm64.State) (cpu : CPUProjection s = CPUProjection other)
    (cells : SameCellsOn (accessedBytes base s message extent) s.mem other.mem) :
    ∃ out otherOut events,
      runObserved base events.length s = some (out,events) ∧
      runObserved base events.length other = some (otherOut,events) ∧
      Footprint (accessedBytes base s message extent) events := by
  let P := accessedBytes base s message extent
  obtain ⟨events,_,within,_,_,schedule⟩ := native_borrowed_all_schedules entry
  obtain ⟨out,left,_,_⟩ := schedule (Environment.serial P) 0 s rfl (fun _ _ => rfl)
  obtain ⟨otherOut,right,_,_⟩ := schedule (Environment.serial P) 0 other cpu cells
  exact ⟨out,otherOut,events, (runScheduled_serial base P events.length 0 s).symm.trans left,
    (runScheduled_serial base P events.length 0 other).symm.trans right,within⟩


theorem restricted_offset {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    (restrictCells (accessedBytes base s message extent) s.mem).read64 (s.readReg64 .x0 + 8) =
      s.mem.read64 (s.readReg64 .x0 + 8) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  apply restrict_keeps
  apply Or.inl
  apply Or.inl
  exact caller_region_contains_offset _ entry.memory.header_valid _ (by change j.val < 16; have := j.isLt; omega)

theorem native_scheduled_noninterference {base s t message message' extent extent' authority authority'}
    (entry : CallerEntry base s message extent authority) (entry' : CallerEntry base t message' extent' authority')
    (same : PublicInputs s t) (size : message.bytes.size = message'.bytes.size)
    (env : Environment (accessedBytes base s message extent))
    (env' : Environment (accessedBytes base t message' extent'))
    (tick tick' : Nat) (cost : Event → Nat) :
    ∃ out other left right,
      runScheduled base env left.length tick s = some (out,left) ∧
      runScheduled base env' right.length tick' t = some (other,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum := by
  obtain ⟨left,serialL,_,lTrace,_,ls⟩ := native_borrowed_all_schedules entry
  obtain ⟨right,serialR,_,rTrace,_,rs⟩ := native_borrowed_all_schedules entry'
  have restricted : PublicInputs (s.setMem (restrictCells (accessedBytes base s message extent) s.mem))
      (t.setMem (restrictCells (accessedBytes base t message' extent') t.mem)) :=
    ⟨same.stack,same.source,same.destination,
      (restricted_offset entry).trans (same.offset.trans (restricted_offset entry').symm),same.returns⟩
  obtain ⟨a,b,⟨events,one,two⟩,_,_⟩ := native_paired entry.restrict entry'.restrict restricted size
  have eq := (lTrace.first_return_unique one).2.trans (rTrace.first_return_unique two).2.symm
  obtain ⟨out,lrun,_,_⟩ := ls env tick s rfl (fun _ _ => rfl)
  obtain ⟨other,rrun,_,_⟩ := rs env' tick' t rfl (fun _ _ => rfl)
  exact ⟨out,other,left,right,lrun,rrun,eq,congrArg (fun trace => (trace.map cost).sum) eq⟩

/-- One finite instruction budget suffices for every legal schedule and every
secret input, scratch and digest state in the same public call class. -/
theorem native_public_instruction_bound {base s message extent authority}
    (entry : CallerEntry base s message extent authority) :
    ∃ steps : Nat,
      ∀ {t message' extent' authority'} (entry' : CallerEntry base t message' extent' authority'),
        PublicInputs s t → message.bytes.size = message'.bytes.size →
        ∀ (env : Environment (accessedBytes base t message' extent')) (tick : Nat),
          ∃ out events, runScheduled base env steps tick t = some (out, events) ∧
            events.length = steps := by
  obtain ⟨left,_,_,lTrace,_,_⟩ := native_borrowed_all_schedules entry
  refine ⟨left.length, ?_⟩
  intro t message' extent' authority' entry' same size env tick
  obtain ⟨right,_,_,rTrace,_,rs⟩ := native_borrowed_all_schedules entry'
  have restricted : PublicInputs (s.setMem (restrictCells (accessedBytes base s message extent) s.mem))
      (t.setMem (restrictCells (accessedBytes base t message' extent') t.mem)) :=
    ⟨same.stack, same.source, same.destination,
      (restricted_offset entry).trans (same.offset.trans (restricted_offset entry').symm), same.returns⟩
  obtain ⟨a,b,⟨events,one,two⟩,_,_⟩ := native_paired entry.restrict entry'.restrict restricted size
  have eq := (lTrace.first_return_unique one).2.trans (rTrace.first_return_unique two).2.symm
  obtain ⟨out, ran, _, _⟩ := rs env tick t rfl (fun _ _ => rfl)
  exact ⟨out, right, by rw [eq]; exact ran, congrArg List.length eq.symm⟩

end Crypto.ARM64.SHA
