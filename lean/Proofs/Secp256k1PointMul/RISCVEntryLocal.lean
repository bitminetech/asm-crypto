import Proofs.Secp256k1PointMul.RISCVEntryFrame

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Secp256k1.PointAdd.RISCV64 (CopyLayout copies source destination Copied copy_prefix
  read64_granted write64_granted)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Baseline (Region)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem local_base {s t : CPU} (stack : t.reg 2#5 = s.reg 2#5 - 400#64) (off : Nat) :
    (frame s).base + BitVec.ofNat 64 (592 + off) = t.reg 2#5 + BitVec.ofNat 64 off := by
  rw [stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  change s.reg 2#5 - 992#64 + 592#64 + BitVec.ofNat 64 off =
    s.reg 2#5 - 400#64 + BitVec.ofNat 64 off
  bv_omega

structure LocalCopy (s t u : CPU) (shape : CopyLayout) (n : Nat) : Prop where
  wrote : Copied shape t u n
  localOnly : ∀ p, ¬(regionSlice (frame s) 0 880).Contains p → u.mem.cells p = t.mem.cells p

theorem EntryFrame.copy_local {base : Addr} {s t : CPU} {events}
    (c : Invocation base s) (prior : EntryFrame base s t events)
    (shape : CopyLayout) (n off : Nat) (bounded : n ≤ 12)
    (src : Readable t.mem (source shape t))
    (fromAlignment : (source shape t).base.toNat % 8 = 0)
    (dst : destination shape t = regionSlice (frame s) (592 + off) 96)
    (fit : 592 + off + 96 ≤ 880) (offset : off % 8 = 0) (separate : (destination shape t).Disjoint (source shape t))
    (start : Nat) (pc : t.pc = base + BitVec.ofNat 64 start)
    (checked : checkFragment (imagesAt base) .main start (liftPoly (copies shape n)) = true) :
    let code := liftPoly (copies shape n)
    let u := execute code t
    EntryFrame base s u (events ++ observations code t) ∧ LocalCopy s t u shape n := by
  let code := liftPoly (copies shape n)
  let u := execute code t
  have valid : (destination shape t).Valid := by
    rw [dst]
    exact regionSlice_valid _ _ _ c.stackWrite.valid (by change _ ≤ 992; omega)
  have memory := copy_prefix shape t n bounded src.valid valid separate
  have write := prior.keeps_write c.stackWrite
  have proveRead (i : Nat) (h : i < n) :
      (Access.read ((source shape t).base + BitVec.ofNat 64 (8 * i)) .double).permitted t.mem = true :=
    read64_granted _ _ src fromAlignment _ (by omega) (by change 8 * i + 8 ≤ 96; omega)
  have proveWrite (i : Nat) (h : i < n) :
      (Access.write ((destination shape t).base + BitVec.ofNat 64 (8 * i)) .double).permitted t.mem = true := by
    rw [dst]
    change (Access.write (((frame s).base + BitVec.ofNat 64 (592 + off)) + BitVec.ofNat 64 (8 * i)) .double).permitted t.mem = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write64_granted _ _ write c.frame_aligned _ (by omega) (by change _ ≤ 992; omega)
  have next := fragment_replay checked pc (prior.path.keeps_code c.loaded)
    (prior.path.keeps_exec (c.executable .main)) (copy_grants shape t n proveRead proveWrite)
  have copied : Copied shape t u n := by
    change Copied shape t (execute code t) n
    rw [execute_liftPoly]
    exact memory
  have held (p : Addr) (away : ¬(regionSlice (frame s) 0 880).Contains p) :
      u.mem.cells p = t.mem.cells p := by
    have outside : ¬(destination shape t).Contains p := by
      rw [dst]
      intro yes
      exact away (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ c.stackWrite.valid
        (by omega) fit (by change 880 ≤ 992; decide) p yes)
    have delta := caller_outside_delta _ valid p outside
    rw [copied.memory]
    exact writeWords_outside _ _ _ n p (by change 96 ≤ _ at delta; omega)
  have stack := copied.registers 2#5 (by decide)
  exact ⟨prior.extend next stack (fun p away => held p (fun hit =>
    away (regionSlice_inside _ _ _ c.stackWrite.valid (by change 880 ≤ 992; decide) p hit))),
    ⟨copied, held⟩⟩


theorem EntryFrame.zero_local {base : Addr} {s t : CPU} {events} (c : Invocation base s)
    (prior : EntryFrame base s t events) (off : Nat) (range : off + 32 ≤ 288) (aligned : off % 8 = 0)
    (start : Nat) (pc : t.pc = base + BitVec.ofNat 64 start)
    (checked : checkFragment (imagesAt base) .main start (zeroCoordinate off) = true) :
    let u := execute (zeroCoordinate off) t
    EntryFrame base s u (events ++ observations (zeroCoordinate off) t) ∧
    u.regs = t.regs ∧ u.pc = t.pc + 8#64 ∧
    u.mem = writeWords t.mem (t.reg 2#5 + BitVec.ofNat 64 off) (fun _ => 0#64) 4 ∧
    ∀ p, ¬(regionSlice (frame s) (592 + off) 32).Contains p → u.mem.cells p = t.mem.cells p := by
  let u := execute (zeroCoordinate off) t
  obtain ⟨regs, advanced, memory⟩ := zero_effect t off
  have valid := regionSlice_valid _ (592 + off) 32 c.stackWrite.valid (by change _ ≤ 992; omega)
  have address : (regionSlice (frame s) (592 + off) 32).base = t.reg 2#5 + BitVec.ofNat 64 off :=
    local_base prior.stack off
  have apart (p : Addr) (outside : ¬(regionSlice (frame s) (592 + off) 32).Contains p) :
      u.mem.cells p = t.mem.cells p := by
    have delta := caller_outside_delta _ valid p outside
    rw [address] at delta
    rw [memory]
    exact writeWords_outside _ _ _ 4 p delta
  have data := zero_grants t off (fun j bound => by
    have ready := write64_granted _ _ (prior.keeps_write c.stackWrite) c.frame_aligned (592 + (off + 8 * j))
      (by omega) (by change _ ≤ 992; omega)
    rwa [local_base prior.stack] at ready)
  have next := fragment_replay checked pc (prior.path.keeps_code c.loaded)
    (prior.path.keeps_exec (c.executable .main)) data
  have sp : u.reg 2#5 = t.reg 2#5 := by simp only [u, Crypto.RISCV64.CPU.reg, regs]
  have after := prior.extend next sp (fun p h => apart p (fun hit =>
    h (regionSlice_inside _ _ _ c.stackWrite.valid (by change _ ≤ 992; omega) p hit)))
  exact ⟨after, regs, advanced, memory, apart⟩


theorem LocalCopy.outside_destination {s t u : CPU} {shape : CopyLayout} {n : Nat}
    (c : LocalCopy s t u shape n) (bounded : n ≤ 12) (valid : (destination shape t).Valid)
    (p : Addr) (outside : ¬(destination shape t).Contains p) : u.mem.cells p = t.mem.cells p := by
  have dist := caller_outside_delta _ valid p outside
  change 96 ≤ _ at dist
  rw [c.wrote.memory]
  exact writeWords_outside _ _ _ n p (by omega)

end Crypto.Secp256k1.PointMul.RISCV64
