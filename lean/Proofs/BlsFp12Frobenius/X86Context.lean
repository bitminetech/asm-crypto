import Proofs.BlsFp12Frobenius.X86Geometry
import Proofs.BlsFp6Mul.X86Context

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 Event MemoryEffect)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (words_agree)

private theorem wrapper_frame {decoder : Array UInt8 → Option Instr} {bytes : List (Array UInt8)} {base : Val}
    {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : Replay decoder bytes base a s ops events t) (p : Val) (outside : ¬ a.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih.trans
    obtain ⟨effect, touched, memory, _⟩ := wrapper_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    have noStore : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      exact outside (by simpa [writes] using (grants.2 access present p witness).2)
    rw [memory, effect.frame _ _ noStore]

private theorem negate_frame {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (run : BlsFpNeg.X86_64.Standard.ActualRules.Replay BlsFpNeg.StandardImage.x86Instructions base a s ops events t) (p : Val)
    (outside : ¬ a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form observed grants _ ih =>
    apply ih.trans
    obtain ⟨effect, touched, memory, _⟩ :=
      BlsFpNeg.X86_64.local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    have noStore : ¬effect.touches p := by
      intro changed
      obtain ⟨access, present, writes, witness⟩ := touched p changed
      exact outside (by simpa [writes] using (grants.2 access present p witness).2)
    rw [memory, effect.frame _ _ noStore]

theorem Path.keeps_unwritten {base : Val} {curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path base a curr events out) (p : Val) (outside : ¬ a.writable p) :
    out.mem.read p = curr.mem.read p := by
  induction path with
  | nil => rfl
  | localSegment head _ ih => exact ih.trans (wrapper_frame head p outside)
  | negate head _ ih => exact ih.trans (negate_frame head p outside)
  | multiply _ head _ ih => exact ih.trans (head.keeps_unwritable p outside)
  | @call curr out events callee _ _ _ _ grants _ ih =>
    apply ih.trans
    let effect : MemoryEffect := .write .q (curr.regs.get .rsp - 8#64) (callee.resume base)
    have apart : ¬effect.touches p := by
      intro touched
      exact outside (grants.2 _ (List.mem_singleton_self _) _ touched).2
    exact effect.frame curr.mem p apart

theorem Path.outside {base : Val} {curr out : Cpu} {a : Authority} {events : List Event} {scope : BorrowScope}
    (path : Path base a curr events out) (rights : ScopedAuthority scope a) (p : Val)
    (outside : ¬ scope.exclusive p) :
    (byteView out.mem).cells p = (byteView curr.mem).cells p := by
  have same := path.keeps_unwritten p (fun h => outside (rights.write p h))
  simp only [byteView, Arm64.Memory.ofFn, same]

theorem Path.loaded {base : Val} (c : Invocation base) {s t : Cpu} {events}
    (path : Path base c.authority s events t) (entries : ∀ im : Image, loaded im.bytes (im.base base) s) :
    ∀ im : Image, loaded im.bytes (im.base base) t := by
  intro im k fit
  have exec := ((c.executeImage im).code k fit).2
  have kept := path.keeps_unwritten _ (c.wx _ exec)
  exact (congrArg UInt8.ofBitVec kept).trans (entries im k fit)

def TablesStable (base : Val) (initial current : Mem) :=
  ∀ (table : Table) p, (table.region base).Contains p → (byteView current).cells p = (byteView initial).cells p

theorem Path.tables {base : Val} (c : Invocation base) {s t : Cpu} {events}
    (path : Path base c.authority s events t) (stable : TablesStable base c.cpu.mem s.mem) :
    TablesStable base c.cpu.mem t.mem := by
  intro table p held
  apply (path.outside c.permissions p ?_).trans (stable table p held)
  rintro (out | stack)
  · exact c.outputTable table p ⟨out, held⟩
  · exact c.stackTable table p ⟨stack, held⟩

theorem TablesStable.negValue {base : Val} (c : Invocation base) {s : Cpu}
    (stable : TablesStable base c.cpu.mem s.mem) :
    readWords (byteView s.mem) (Table.region base .negPool).base = BlsFpNeg.modulusWords := by
  rw [← c.negModulus]
  apply words_agree _ _
  · have fit := c.tableValid .negPool
    change (Table.region base .negPool).base.toNat + 48 ≤ 2^64 at fit
    change (Table.region base .negPool).base.toNat + 48 ≤ 2^64
    omega
  · intro p held
    apply stable .negPool
    change (Table.region base .negPool).base.toNat ≤ p.toNat ∧ p.toNat < (Table.region base .negPool).base.toNat + 48
    change (Table.region base .negPool).base.toNat ≤ p.toNat ∧ p.toNat < (Table.region base .negPool).base.toNat + 48 at held
    exact ⟨held.1, by have := held.2; omega⟩

theorem TablesStable.modulusValue {base : Val} (c : Invocation base) {s : Cpu}
    (stable : TablesStable base c.cpu.mem s.mem) (op : BlsFp2MulStandard.Operation) :
    readWords (byteView s.mem) (Table.region base (.pool op)).base = BlsFpNeg.modulusWords := by
  rw [← c.modulus op]
  apply words_agree _ _
  · exact Nat.le_trans (Nat.add_le_add_left (show 48 ≤ (Table.region base (.pool op)).bytes by
      cases ‹FeatureProfile› with | mk fast => cases fast <;> cases op <;> first | (change 48 ≤ 48; decide) | (change 48 ≤ 56; decide)) _) (c.tableValid (.pool op))
  · intro p belongs
    apply stable (.pool op)
    refine ⟨belongs.1, lt_of_lt_of_le belongs.2 (Nat.add_le_add_left ?_ _)⟩
    cases ‹FeatureProfile› with | mk fast => cases fast <;> cases op <;> first | (change 48 ≤ 48; decide) | (change 48 ≤ 56; decide)

theorem TablesStable.inverseValue {base : Val} (c : Invocation base) {s : Cpu}
    (stable : TablesStable base c.cpu.mem s.mem) :
    s.mem.readSize .q ((Table.region base (.pool .multiply)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  rw [← c.inverse, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w : (Table.region base (.pool .multiply)).bytes = 56 := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> rfl
  exact stable (.pool .multiply) _ (caller_region_contains_offset _ (c.tableValid (.pool .multiply)) _ (by rw [w]; have := j.isLt; omega))

theorem TablesStable.factorValue {base : Val} (c : Invocation base) {s : Cpu}
    (stable : TablesStable base c.cpu.mem s.mem) (i : Fin 6) :
    readFp2 (byteView s.mem) (laneAddr (powers base) i) = table i := by
  rw [← c.powersValue i]
  apply fp2_bytes_agree _ _ (lane_valid (c.tableValid .powers) i)
  intro p held
  exact stable .powers p (lane_inside (c.tableValid .powers) i p held)

end Crypto.BlsFp12Frobenius.X86_64
