import Proofs.BlsG1Add.RISCVStandardAmbient
import Proofs.KzgG1Lincomb.RISCVScalarService
import Proofs.KzgG1Lincomb.AddBuffers

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Kzg.G1Fft (Frame)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Add.Standard (stages)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Add.Standard.RISCV64
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

namespace Session.Add
variable {w : Session} {s t : CPU} {b : Bool} {op : Site} {c : Cursor}

def address (w : Session) := receiver w.base .sum

structure Code (rom : Region → Prop) (base : Address) (cpu : CPU) : Prop where
  text : ∀ r, rom (extent cpu r)
  pools : ∀ q, rom (poolRegion cpu q)
  one : rom (oneRegion cpu)
  placed : Placed cpu cpu
  readPool : ∀ op, ReadWindow (poolRegion cpu op) cpu.mem
  readOne : ReadWindow (oneRegion cpu) cpu.mem
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords cpu.mem (poolRegion cpu op).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def Loaded (k : Storage w) := ∀ (b : Bool) (s : CPU), SameImage k.rom (w.entry b) s →
  s.pc = address w → Code k.rom (address w) s

variable (k : Storage w) (h : w.Incoming b op c s) (g : Addition op)
include h g in
theorem pc_eq : s.pc = address w := by
  rw [h.site]
  unfold Addition at g
  unfold address receiver delta
  rw [if_neg g]
  rfl

include h g in
theorem buffers : AddBuffers w.req w.frame (view s) (Crypto.BlsG1Add.Standard.RISCV64.layout s) :=
  g.regions h.operands h.input h.params.1 h.params.2.1 (h.params.2.2 g.third)

include h k in
theorem space : Scratch w.frame (stackRegion s) := by
  rw [stackRegion,show (2 : BitVec 5) = 2#5 from rfl,h.stack]
  exact FrameFit.slice w.layout.good (below := 1504) (by decide) (Nat.le_trans (by decide) k.room)

theorem read_window {a : Region} (v : a.Valid) (al : a.base.toNat % 8 = 0)
    (grant : ∀ p, a.Contains p → s.mem.canRead p 1 = true) :
    ReadWindow a s.mem := by
  intro i div fit
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_read _ _ v grant i 8 fit⟩
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem write_window {a : Region} (v : a.Valid) (al : a.base.toNat % 8 = 0)
    (grant : ∀ p, a.Contains p → s.mem.canWrite p 1 = true) :
    WriteWindow a s.mem := by
  intro i div fit
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_write _ _ v grant i 8 fit⟩
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

include h in
theorem stack_aligned : (stackRegion s).base.toNat % 8 = 0 := by
  have al := h.aligned
  simp only [stackRegion,show (2 : BitVec 5) = 2#5 from rfl,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

def prepareCall (k : Storage w) (h : w.Incoming b op c s) (g : Addition op)
    (im : Code k.rom (address w) s) : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Call (address w) where
  cpu := s
  pc := pc_eq h g
  codeValid := fun r => (k.fixed _ (im.text r)).valid
  poolValid := fun q => (k.fixed _ (im.pools q)).valid
  oneValid := (k.fixed _ im.one).valid
  stackValid := (space k h).valid
  sourceValid := fun side => ((buffers h g).input side).valid
  outputValid := (buffers h g).output.valid
  disjoint := (buffers h g).separate
  stackSource := fun side => ((buffers h g).input side).avoid (space k h)
  stackOutput := (buffers h g).output.avoid (space k h)
  stackPool := fun q => k.below (im.pools q) (space k h)
  stackOne := k.below im.one (space k h)
  stackCode := fun r => k.below (im.text r) (space k h)
  outPool := fun q => k.safe (im.pools q) (buffers h g).output
  outOne := k.safe im.one (buffers h g).output
  outCode := fun r => k.safe (im.text r) (buffers h g).output
  sourceAligned := fun side => ((buffers h g).input side).aligned
  outputAligned := (buffers h g).output.aligned
  canonical := (buffers h g).canonical
  curveFirst := ((buffers h g).points false).2
  curveSecond := ((buffers h g).points true).2
  placed := im.placed
  readPool := im.readPool
  readOne := im.readOne
  oneMatches := im.oneMatches
  modulusMatches := im.modulusMatches
  inverseMatches := im.inverseMatches
  stackAligned := h.aligned
  returnAligned := h.returned
  readSource := fun side => read_window (s := s) ((buffers h g).input side).valid ((buffers h g).input side).aligned <|
    fun p hp => h.active.ready.read p (((buffers h g).input side).readable p hp)
  readStack := read_window (s := s) (space k h).valid (stack_aligned h) <|
    fun p hp => h.active.ready.read p (.inr (w.layout.child p ((space k h).inside p hp)))
  writeStack := write_window (s := s) (space k h).valid (stack_aligned h) <|
    fun p hp => h.active.ready.write p (.inr (w.layout.child p ((space k h).inside p hp)))
  writeOutput := write_window (s := s) (buffers h g).output.valid (buffers h g).output.aligned <|
    fun p hp => h.active.ready.write p ((buffers h g).output.writable p hp)

#print axioms prepareCall
end Session.Add

end Crypto.Kzg.G1Lincomb.RISCV64
