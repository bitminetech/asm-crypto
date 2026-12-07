import Proofs.SHA512Blocks.X86OrdinaryBlockGeometry

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView_read byteView_write64)
open Crypto.BlsFpNeg.X86_64 (LocalForm local_memory_effect)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_write64_outside_ne)

theorem fragmentKeepsByte {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {base : Val} {rights : Authority} {s : Cpu} {ops : List Instr}
    (frag : MachineSeedAccess decoder image base rights s ops) (p : Val)
    (away : ∀ a ∈ (blockObservation ops s).flatMap (fun e => e.2.2), a.write = true → ¬ Crypto.X86_64.DataByte a p) :
    (run ops s).mem.read p = s.mem.read p := by
  induction frag with
  | nil => rfl
  | @next s i tail first rest ih =>
    have member (a : Crypto.ARM64.Imported.DataAccess) :
        a ∈ (blockObservation (i :: tail) s).flatMap (fun e => e.2.2) ↔
          a ∈ first.data ∨ a ∈ (blockObservation tail (step i s)).flatMap (fun e => e.2.2) := by
      simp only [blockObservation, first.reads, Option.getD_some, List.flatMap_cons, List.mem_append]
    obtain ⟨⟨shape, eq⟩, _⟩ := Option.isSome_iff_exists.mp first.allowedForm
    obtain ⟨effect, touch, mem, _⟩ := local_memory_effect i s s.mem first.data
      (.scalar ⟨shape, eq⟩) first.live first.reads (fun _ _ => rfl)
    have keep : ¬effect.touches p := by
      intro h
      obtain ⟨a, found, write, byte⟩ := touch p h
      exact away a ((member a).mpr (.inl found)) write byte
    have read : (step i s).mem.read p = s.mem.read p := by rw [mem, effect.frame _ _ keep]
    exact (ih (fun a found => away a ((member a).mpr (.inr found)))).trans read

theorem pathKeepsByte {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {base : Val} {rights : Authority} {s t : Cpu}
    (path : MachineSeedPath decoder image base rights s t) (p : Val) (unwritable : ¬ rights.writable p) :
    t.mem.read p = s.mem.read p := by
  obtain ⟨_, _, replay⟩ := path
  induction replay with
  | nil => rfl
  | @step u out i code events data live fetched form observed grants later ih =>
    obtain ⟨effect, touch, mem, _⟩ := local_memory_effect i u u.mem data form live observed (fun _ _ => rfl)
    have keep : ¬ effect.touches p := by
      intro h
      obtain ⟨a, found, write, byte⟩ := touch p h
      exact unwritable (by simpa only [write, if_true] using (grants.2 a found p byte).2)
    have one : (step i u).mem.read p = u.mem.read p := by rw [mem, effect.frame _ _ keep]
    exact ih.trans one

private theorem fragmentReadOnly {decoder : Array UInt8 → Option Instr} {image : List (Array UInt8)}
    {base : Val} {rights : Authority} {s : Cpu} {ops : List Instr} (frag : MachineSeedAccess decoder image base rights s ops)
    (p : Val) (unwritable : ¬rights.writable p) : (run ops s).mem.read p = s.mem.read p := by
  induction frag with
  | nil => rfl
  | @next s i tail first rest ih =>
    obtain ⟨⟨shape, eq⟩, _⟩ := Option.isSome_iff_exists.mp first.allowedForm
    obtain ⟨effect, touch, mem, _⟩ := local_memory_effect i s s.mem first.data
      (.scalar ⟨shape, eq⟩) first.live first.reads (fun _ _ => rfl)
    have keep : ¬effect.touches p := by
      intro h
      obtain ⟨a, found, write, byte⟩ := touch p h
      exact unwritable (by simpa only [write, if_true] using (first.grants.2 a found p byte).2)
    have read : (step i s).mem.read p = s.mem.read p := by rw [mem, effect.frame _ _ keep]
    exact ih.trans read

theorem callReadOnly {image : List (Array UInt8)} {base : Val} {rights : Authority} {s : Cpu}
    {off : Nat} {delta : Val} (stage : SeedCallPlacement image base rights s off delta) (p : Val)
    (unwritable : ¬rights.writable p) : (step (seedCall delta) s).mem.read p = s.mem.read p := by
  have separate (b : Fin 8) : p ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 b.val := by
    intro eq
    have member : ({write := true, address := s.regs.get .rsp - 8#64, bytes := 8} :
        Crypto.ARM64.Imported.DataAccess) ∈ seedCallAccess s := by simp only [seedCallAccess, List.mem_singleton]
    exact unwritable ((stage.grant.2 _ member p ⟨b.val, b.isLt, eq⟩).2)
  have memory := (call_operands s delta stage.live stage.canonical).2.2.2.2.2
  rw [memory, ← byteView_read, byteView_write64, read8_write64_outside_ne _ _ _ _ separate, byteView_read]

set_option maxRecDepth 8192 in
theorem ordinaryBlockReadOnly {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonzero : blockCount (updateEntry s) ≠ 0#64) (p : Val)
    (outside : 1032 ≤ (p - (s.regs.get .rsp - 1032#64)).toNat)
    (keep : ¬(logicalAuthority base s m extent).writable p) :
    (compressorEntry (updateEntry s)).mem.read p = s.mem.read p := by
  have site := ordinaryBlockDispatch caller nonzero
  have gate := ordinaryUpdateGate caller
  have desc := ordinaryUpdateDescriptor caller
  have first := ordinaryUpdateSavedOutside caller p outside
  exact (callReadOnly site.call p keep).trans ((fragmentReadOnly site.args p keep).trans
    ((fragmentReadOnly site.buffers p keep).trans ((fragmentReadOnly gate.gate p keep).trans
      ((fragmentReadOnly gate.refill p keep).trans ((fragmentReadOnly desc.admission p keep).trans first)))))

end Crypto.SHA512Blocks.X86_64.Caller
