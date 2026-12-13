import Proofs.Ed25519Verify.X86Cursor

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Native (Replay)

set_option maxRecDepth 10000 in
theorem OuterRegisters.regionAt {root s : Cpu} (regs : OuterRegisters root s)
    (off len : Nat) : regionSlice (frame root) (1176+off) len =
        ⟨s.regs.get .rsp + BitVec.ofNat 64 off, len⟩ := by
  unfold regionSlice frame
  rw [regs.stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  bv_omega

def KeepsSlice (before after : Cpu) (area : Region) : Prop :=
  ∀ p, area.Contains p → after.mem.read p = before.mem.read p

theorem KeepsSlice.trans {a b c : Cpu} {region : Region}
    (ab : KeepsSlice a b region) (bc : KeepsSlice b c region) : KeepsSlice a c region :=
  fun p hit => (bc p hit).trans (ab p hit)

theorem KeepsSlice.field {before after : Cpu} {area : Region}
    (keep : KeepsSlice before after area) (valid : area.Valid) (len : area.bytes = 32) :
    fieldAt after area.base = fieldAt before area.base := by
  apply Crypto.Ed25519.FePow.X86_64.field_eq_of_bytes
  intro i
  exact keep _ (caller_region_contains_offset _ valid i.val (len.symm ▸ i.isLt))

theorem KeepsSlice.point {before after : Cpu} {area : Region}
    (keep : KeepsSlice before after area) (valid : area.Valid) (len : area.bytes = 128) :
    Crypto.Ed25519.PointAdd.X86_64.pointAt after area.base =
      Crypto.Ed25519.PointAdd.X86_64.pointAt before area.base := by
  apply Vector.ext
  intro i bound
  simp only [Crypto.Ed25519.PointAdd.X86_64.pointAt, Vector.getElem_ofFn]
  rw [keep _ (caller_region_contains_offset _ valid i (len.symm ▸ bound))]

theorem EntryInput.returnedNative {profile base scope root s out stage seen events}
    (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s (Stage.start stage))
    (target : canonical (Stage.address stage base) = true)
    (run : Replay scope (Stage.entry stage s) events out)
    (pc : out.rip = Stage.continuation stage base) (live : out.ms = none)
    (sp : out.regs.get .rsp = s.regs.get .rsp)
    (regs : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i))
    (scratch scratchSize dest destSize : Nat)
    (scratchFit : scratch + scratchSize ≤ 1792) (destFit : dest + destSize ≤ 1792)
    (memory : ∀ p, ¬(regionSlice (frame root) scratch scratchSize).Contains p →
      ¬(regionSlice (frame root) dest destSize).Contains p → out.mem.read p = (stage.entry s).mem.read p) :
    Cursor base root scope (seen ++ (stage.trace base (s.regs.get .rsp) ++ events)) out (stage.site + 5) ∧
    (∀ p, ¬(regionSlice (frame root) 1168 8).Contains p →
      ¬(regionSlice (frame root) scratch scratchSize).Contains p →
      ¬(regionSlice (frame root) dest destSize).Contains p → out.mem.read p = s.mem.read p) := by
  obtain ⟨call, _⟩ := c.dispatch stage cursor.replay cursor.regs.stack cursor.pc cursor.live target
  have keeps p link stack output := (memory p stack output).trans (c.childFrame stage cursor rfl target p link)
  refine ⟨cursor.advance (call.append run) pc live sp regs ?_, keeps⟩
  intro j fit
  exact keeps _ (c.savedOutside (off := 1168) (len := 8) (by decide) j fit)
      (c.savedOutside scratchFit j fit) (c.savedOutside destFit j fit)

theorem EntryInput.returnedChild {profile base scope root s out stage seen events}
    (c : EntryInput profile base scope root)
    (cursor : Cursor base root scope seen s (Stage.start stage))
    (target : canonical (Stage.address stage base) = true)
    (run : Crypto.Ed25519.Sign.X86_64.Replay scope (Stage.entry stage s) events out)
    (pc : out.rip = Stage.continuation stage base) (live : out.ms = none)
    (sp : out.regs.get .rsp = s.regs.get .rsp)
    (regs : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i))
    (scratch scratchSize dest destSize : Nat)
    (scratchFit : scratch + scratchSize ≤ 1792) (destFit : dest + destSize ≤ 1792)
    (memory : ∀ p, ¬(regionSlice (frame root) scratch scratchSize).Contains p →
      ¬(regionSlice (frame root) dest destSize).Contains p → out.mem.read p = (stage.entry s).mem.read p) :
    Cursor base root scope (seen ++ (stage.trace base (s.regs.get .rsp) ++ events)) out (stage.site + 5) ∧
    (∀ p, ¬(regionSlice (frame root) 1168 8).Contains p →
      ¬(regionSlice (frame root) scratch scratchSize).Contains p →
      ¬(regionSlice (frame root) dest destSize).Contains p → out.mem.read p = s.mem.read p) :=
  c.returnedNative cursor target (Replay.ofSign run) pc live sp regs
    scratch scratchSize dest destSize scratchFit destFit memory

end Crypto.Ed25519.Verify.X86_64
