import Proofs.P256PointAdd.X86Data
import Proofs.Secp256k1PointMul.X86EntryFrame

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (DataByte Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointAdd.X86_64 (CopyLayout copies source destination copy_prefix Copied copy_data)
open Crypto.Poly1305.X86_64 (data_grants_of_events DataPermitted)
open Crypto.P256.PointLoad.X86_64 (Readable Writable permits_read permits_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

theorem local_base {s t : Cpu} (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) (off : Nat) :
    (frame s).base + BitVec.ofNat 64 (568 + off) = t.regs.get .rsp + BitVec.ofNat 64 off := by
  rw [stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  change s.regs.get .rsp - 912#64 + 568#64 + BitVec.ofNat 64 off =
    s.regs.get .rsp - 344#64 + BitVec.ofNat 64 off
  bv_omega

structure LocalCopy (s t u : Cpu) (shape : CopyLayout) (n : Nat) : Prop where
  effects : Copied shape t u n
  except : ∀ p, ¬(regionSlice (frame s) 0 856).Contains p → u.mem.read p = t.mem.read p

theorem copy_grants {a : Authority} (shape : CopyLayout) (s : Cpu) (n : Nat) (live : s.ms = none)
    (read : ∀ i < n, DataPermitted a ⟨false, (source shape s).base + BitVec.ofNat 64 (8 * i), 8⟩)
    (write : ∀ i < n, DataPermitted a ⟨true, (destination shape s).base + BitVec.ofNat 64 (8 * i), 8⟩) :
    Crypto.Poly1305.X86_64.DataGrants a (copies shape n) s := by
  apply data_grants_of_events (copy_data _ _ _ live)
  intro event present
  obtain ⟨i, bounded, present⟩ := List.mem_flatMap.mp present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact read i (List.mem_range.mp bounded)
  · exact write i (List.mem_range.mp bounded)

theorem EntryFrame.copy_local {base : Val} {a : Authority} {s t : Cpu} {events}
    (c : Invocation base a s) (prior : EntryFrame base a s t events)
    (shape : CopyLayout) (n off : Nat) (bounded : n ≤ 12) (src : Readable a (source shape t))
    (dst : destination shape t = regionSlice (frame s) (568 + off) 96)
    (fit : 568 + off + 96 ≤ 856) (separate : (destination shape t).Disjoint (source shape t))
    (start : Nat) (pc : t.rip = base + BitVec.ofNat 64 start)
    (checked : checkFragment start (copies shape n) = true) :
    let code := copies shape n
    let u := execute code t
    EntryFrame base a s u (events ++ parentTrace code t) ∧ LocalCopy s t u shape n := by
  let code := copies shape n
  let u := execute code t
  have target : Writable a (destination shape t) := by
    rw [dst]
    refine ⟨regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 912; omega), ?_⟩
    intro p inside
    exact c.stackWrite.grant p (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 912; omega) p inside)
  have copied := copy_prefix shape t n bounded prior.live src.valid target.valid separate
  have read i (h : i < n) : DataPermitted a ⟨false, (source shape t).base + BitVec.ofNat 64 (8 * i), 8⟩ :=
    permits_read src _ _ (by change 8 * i + 8 ≤ 96; omega)
  have write i (h : i < n) : DataPermitted a ⟨true, (destination shape t).base + BitVec.ofNat 64 (8 * i), 8⟩ :=
    permits_write target _ _ (by change 8 * i + 8 ≤ 96; omega)
  have next := fragment_replay checked pc (prior.code c .main) (c.executable .main)
    (copy_grants shape t n prior.live read write) copied.live
  have kept (p : Val) (outside : ¬(regionSlice (frame s) 0 856).Contains p) :
      u.mem.read p = t.mem.read p := by
    have disjoint : ¬(destination shape t).Contains p := by
      rw [dst]
      exact fun h => outside (regionSlice_subset _ _ _ _ _ c.stackWrite.valid
        (by omega) fit (by change 856 ≤ 912; decide) p h)
    have dist := caller_outside_delta _ target.valid p disjoint
    change 96 ≤ _ at dist
    have stable : (byteView u.mem).cells p = (byteView t.mem).cells p := by
      rw [copied.memory]
      exact writeWords_outside _ _ _ n p (by omega)
    rw [← byteView_read, ← byteView_read]
    exact read8_of_cell _ stable
  have stack := copied.registers .rsp (by decide)
  exact ⟨prior.extend next copied.live stack (fun p h => kept p (fun inside =>
    h (regionSlice_inside _ _ _ c.stackWrite.valid (by change 856 ≤ 912; decide) p inside))),
    ⟨copied, kept⟩⟩


theorem LocalCopy.outside_destination {s t u : Cpu} {shape : CopyLayout} {n : Nat}
    (c : LocalCopy s t u shape n) (bounded : n ≤ 12) (valid : (destination shape t).Valid)
    (p : Val) (outside : ¬(destination shape t).Contains p) : u.mem.read p = t.mem.read p := by
  have dist := caller_outside_delta _ valid p outside
  change 96 ≤ _ at dist
  have same : (byteView u.mem).cells p = (byteView t.mem).cells p := by
    rw [c.effects.memory]
    exact writeWords_outside _ _ _ n p (by omega)
  rw [← byteView_read, ← byteView_read]
  exact read8_of_cell _ same

end Crypto.Secp256k1.PointMul.X86_64
