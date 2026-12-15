import Proofs.Secp256k1PointMul.X86Invocation

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution enteredCaller entered_caller_state DataGrants
  dataEvents dataEvents_append data_grants_of_events pushData push_observations)
open Crypto.HMACSHA256.X86_64 (saveSlots pushedMemory)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure EntryFrame (base : Val) (a : Authority) (s t : Cpu) (events : List Event) : Prop where
  path : LinkedReplay (family base) a s events t
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  live : t.ms = none
  outside : ∀ p, ¬(frame s).Contains p → t.mem.read p = s.mem.read p

theorem EntryFrame.extend {base : Val} {a : Authority} {s t u : Cpu} {one two}
    (old : EntryFrame base a s t one) (path : LinkedReplay (family base) a t two u) (live : u.ms = none)
    (stack : u.regs.get .rsp = t.regs.get .rsp)
    (outside : ∀ p, ¬(frame s).Contains p → u.mem.read p = t.mem.read p) :
    EntryFrame base a s u (one ++ two) :=
  ⟨old.path.append path, stack.trans old.stack, live, fun p h => (outside p h).trans (old.outside p h)⟩

theorem EntryFrame.code {base : Val} {a : Authority} {s t : Cpu} {events}
    (old : EntryFrame base a s t events) (c : Invocation base a s) (i : Image) :
    Crypto.X86_64.FieldReplay.loaded ((family base).bytes i) ((family base).address i) t :=
  old.path.keeps_code ⟨(c.executable i).code, (c.executable i).separate⟩ (c.code i)

theorem save_data (s : Cpu) (live : s.ms = none) :
    dataEvents saveCode s = some (pushData saveSlots (s.regs.get .rsp)) := by
  unfold saveCode Crypto.Poly1305.X86_64.callerEnter
  rw [dataEvents_append, push_observations _ _ live]
  rfl

private theorem push_slot (s : Cpu) (n : Nat) :
    (frame s).base + BitVec.ofNat 64 (864 + 8 * n) = s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * n) := by
  change s.regs.get .rsp - 912#64 + BitVec.ofNat 64 (864 + 8 * n) = _
  rw [BitVec.ofNat_add]
  bv_omega

theorem Invocation.save_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a saveCode s := by
  apply data_grants_of_events (save_data s c.live)
  intro action belongs p hit
  have offsets :
      pushData saveSlots (s.regs.get .rsp) =
        (List.range 6).map (fun n => ⟨true, s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - n)), 8⟩) := by
    rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
    simp [pushData, saveSlots, Crypto.Poly1305.X86_64.writeWord,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]

  rw [offsets] at belongs
  obtain ⟨n, within, rfl⟩ := List.mem_map.mp belongs
  obtain ⟨j, less, rfl⟩ := hit
  change j < 8 at less
  have bound := List.mem_range.mp within
  have here : (frame s).Contains
      (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - n)) + BitVec.ofNat 64 j) := by
    rw [← push_slot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.stackWrite.valid _ (by change _ < 912; omega)
  exact c.stackWrite.grant _ here

theorem save_entry {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    let t := execute saveCode s
    EntryFrame base a s t (parentTrace saveCode s) ∧
    t.rip = base + 17#64 ∧ t.regs = s.regs.set .rsp (s.regs.get .rsp - 344#64) ∧ t.mem = pushedMemory s 6 := by
  let t := execute saveCode s
  have native := caller_enter_execution s 296#64 7 c.live
  have opened := entered_caller_state s 296#64 7
  have same : t = enteredCaller s 296#64 7 := native
  have tLive : t.ms = none := (congrArg Cpu.ms same).trans (opened.1.trans c.live)
  have reg : t.regs = s.regs.set .rsp (s.regs.get .rsp - 344#64) := by
    rw [same, opened.2.2.1, callerStack, BitVec.sub_sub]
    rfl
  have pc : t.rip = base + 17#64 := by
    rw [same, opened.2.1, c.pc]
    rfl
  have mem : t.mem = pushedMemory s 6 := (congrArg Cpu.mem same).trans opened.2.2.2
  have path := fragment_replay boundary_checked.1 (show s.rip = base + 0#64 by simp [c.pc])
    (c.code .main) (c.executable .main) c.save_grants tLive
  have stack : t.regs.get .rsp = s.regs.get .rsp - 344#64 := by rw [reg, Regs.get_set_same]
  refine ⟨⟨path, stack, tLive, ?_⟩, pc, reg, mem⟩
  intro p far
  have range : (saved s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change 912 ≤ 912; decide)
  have outside : ¬(saved s).Contains p := by
    rw [saved_slice]
    exact fun h => far (regionSlice_inside _ _ _ c.stackWrite.valid (by change 912 ≤ 912; decide) p h)
  have farSave := caller_outside_delta _ range p outside
  have bound : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := farSave
  rw [mem, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p bound

end Crypto.Secp256k1.PointMul.X86_64
