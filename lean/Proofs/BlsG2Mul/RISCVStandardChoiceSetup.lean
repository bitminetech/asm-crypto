import Proofs.BlsG2Mul.RISCVStandardChildTrace
import Proofs.BlsG2Mul.RISCVStandardBitSaved
import Proofs.BlsG2Mul.RISCVStandardBitTrace
import Proofs.BlsG2Mul.RISCVStandardSelectOutside
import Proofs.BlsG2Mul.RISCVStandardCopyPublic
import Proofs.BlsG2Mul.RISCVStandardInitPublic
import Proofs.BlsG2Mul.RISCVStandardCopyOutside
import Proofs.BlsG2Mul.RISCVStandardInitOutside

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (G1 G2)
open Crypto.Baseline (Region)

theorem copy_count (s : CPU) (n : Nat) : (copyTrace s n).length = n * roundCopy.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copyTrace, List.length_append, observations_count, ih, Nat.succ_mul]

theorem select_count (s : CPU) (n : Nat) : (selectTrace s n).length = n * selectRound.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectTrace, List.length_append, observations_count, ih, Nat.succ_mul]

def inputPoint (s : CPU) := decode (readPoint s.mem (point s))
def inputScalar (s : CPU) := (readLimbs s.mem (scalarPtr s)).value
def pick (s : CPU) (i : Fin 256) := if (inputScalar s).testBit i.val then inputPoint s else G1.zero

variable {base : Word} {c : Invocation base} {s : CPU}

theorem Current.input (h : Current c s) : Holds s.mem (point c.cpu) (inputPoint c.cpu) :=
  c.canonical.holds.preserve c.sourceValid (fun p hit => h.outside p (by
    rintro (out|st)
    · exact c.disjoint _ ⟨out,hit⟩
    · exact c.stackSource _ ⟨st,hit⟩))

theorem Active.bit (a : Active c s)  : readLimbs s.mem (s.reg 18) = readLimbs c.cpu.mem (scalarPtr c.cpu) := by
  have same (off : Nat) (fit : off+8 ≤ 32) :
      s.mem.read64 (scalarPtr c.cpu+BitVec.ofNat 64 off) =
        c.cpu.mem.read64 (scalarPtr c.cpu+BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ c.scalarValid (off+j.val) (by change _ < 32; omega)
    exact a.outside _ (by
      rintro (out|st)
      · exact c.outScalar _ ⟨out,hit⟩
      · exact c.stackScalar _ ⟨st,hit⟩)
  have w : s.mem.read64 (scalarPtr c.cpu) = c.cpu.mem.read64 (scalarPtr c.cpu) := by simpa using same 0 (by decide)
  have x : s.mem.read64 (scalarPtr c.cpu+8#64) = c.cpu.mem.read64 (scalarPtr c.cpu+8#64) := same 8 (by decide)
  have y : s.mem.read64 (scalarPtr c.cpu+16#64) = c.cpu.mem.read64 (scalarPtr c.cpu+16#64) := same 16 (by decide)
  have z : s.mem.read64 (scalarPtr c.cpu+24#64) = c.cpu.mem.read64 (scalarPtr c.cpu+24#64) := same 24 (by decide)
  simp only [readLimbs,a.key,w,x,y,z]


variable {t : CPU} {e : Trace}

theorem Active.update (a : Active c s) (slot : Slot) (path : Replay (linkedAt c.cpu) s e t)
    (regs : LoopRegisters s t) (frame : ∀ p, ¬(slot.region c.cpu).Contains p → t.mem.cells p = s.mem.cells p) :
    Active c t :=
  ⟨a.toCurrent.advance path (fun p hp => frame p (fun hit => hp (c.slot_exclusive slot p hit))),
    regs.stack.trans a.sp,regs.result.trans a.res,regs.scalar.trans a.key,regs.point.trans a.src,
    regs.literal.trans a.inf,fun p hit => (frame p (fun u => c.slot_saved slot p ⟨u,hit⟩)).trans (a.slots p hit)⟩

theorem Active.simple (a : Active c s) (path : Replay (linkedAt c.cpu) s e t)
    (mem : t.mem = s.mem) (keep : ∀ r, r ≠ 19#5 → t.reg r = s.reg r) : Active c t :=
  ⟨a.toCurrent.advance path (fun p _ => by rw [mem]),
    (keep 2 (by decide)).trans a.sp,(keep 9 (by decide)).trans a.res,(keep 18 (by decide)).trans a.key,
    (keep 20 (by decide)).trans a.src,(keep 21 (by decide)).trans a.inf,fun p hit => by rw [mem];exact a.slots p hit⟩

theorem Active.copyRights (a : Active c s) (slot : Slot) (i : Nat) (hi : i < 36) :
    (Access.read (s.reg 21 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
    (Access.write (slot.addr c.cpu + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true := by
  rw [a.inf]
  exact ⟨a.grants _ (c.readInfinity (8 * i) (by omega) (by change _ ≤ 288; omega)),
    a.grants _ (c.slot_write slot (8 * i) (by omega) (by change _ ≤ 288; omega))⟩

def initEvents (s : CPU) := observations initArgs s ++ copyTrace (execute initArgs s) 36

theorem Active.initPoint (a : Active c s) (pc : s.pc = c.cpu.pc+70#64) :
    Replay (linkedAt c.cpu) s (initEvents s) (initializedInfinity s) ∧ Active c (initializedInfinity s) ∧
    (initializedInfinity s).pc = c.cpu.pc + 96#64 ∧ (initializedInfinity s).reg 19 = s.reg 19 ∧
    Holds (initializedInfinity s).mem (Slot.acc.addr c.cpu) G1.zero ∧
    ∀ p, ¬(Slot.acc.region c.cpu).Contains p → (initializedInfinity s).mem.cells p = s.mem.cells p := by
  have dest : s.reg 2#5 = Slot.acc.addr c.cpu := by exact a.sp
  have lit : InfinityModelLoaded s.mem (s.reg 21) := by rw [a.inf]; exact a.toCurrent.literal
  have dv : (pointRegion (s.reg 2#5)).Valid := by rw [dest]; exact c.valid .acc
  have sv : (pointRegion (s.reg 21)).Valid := by rw [a.inf]; exact c.infinityValid
  have sep : (pointRegion (s.reg 2#5)).Disjoint (pointRegion (s.reg 21)) := by
    rw [dest,a.inf]
    exact c.slot_away .acc c.outInfinity c.stackInfinity
  obtain ⟨path,v,ip,sp,res,key,counter,src,inf⟩ := initialize_infinity_exact _ _ a.placed.main_code
    a.placed.grants pc lit dv sv sep (by rw [dest]; exact a.copyRights .acc)
  have run := embed_main path
  have outside (p : Word) (out : ¬(Slot.acc.region c.cpu).Contains p) :
      (initializedInfinity s).mem.cells p = s.mem.cells p :=
    initialized_infinity_frame s dv sv sep p (by rw [dest]; exact out)
  rw [dest] at v
  exact ⟨run,a.update .acc run ⟨sp,res,key,counter,src,inf⟩ outside,ip,counter,v,outside⟩

def copyEvents (s : CPU) := observations copyArgs s ++ copyTrace (execute copyArgs s) 36

theorem Active.copyPoint (a : Active c s) (pc : s.pc = c.cpu.pc+108#64) :
    Replay (linkedAt c.cpu) s (copyEvents s) (copiedInfinity s) ∧ Active c (copiedInfinity s) ∧
    (copiedInfinity s).pc = c.cpu.pc + 136#64 ∧ (copiedInfinity s).reg 19 = s.reg 19 ∧
    Holds (copiedInfinity s).mem (Slot.selected.addr c.cpu) G1.zero ∧
    ∀ p, ¬(Slot.selected.region c.cpu).Contains p → (copiedInfinity s).mem.cells p = s.mem.cells p := by
  have dest : s.reg 2#5 + 288#64 = Slot.selected.addr c.cpu := congrArg (· + 288#64) a.sp
  have lit : InfinityModelLoaded s.mem (s.reg 21) := by rw [a.inf]; exact a.toCurrent.literal
  have dv : (pointRegion (s.reg 2#5 + 288#64)).Valid := by rw [dest]; exact c.valid .selected
  have sv : (pointRegion (s.reg 21)).Valid := by rw [a.inf]; exact c.infinityValid
  have sep : (pointRegion (s.reg 2#5 + 288#64)).Disjoint (pointRegion (s.reg 21)) := by
    rw [dest,a.inf]
    exact c.slot_away .selected c.outInfinity c.stackInfinity
  obtain ⟨path,v,ip,sp,res,key,counter,src,inf⟩ := copy_infinity_exact _ _ a.placed.main_code
    a.placed.grants pc lit dv sv sep (by rw [dest]; exact a.copyRights .selected)
  have run := embed_main path
  have outside (p : Word) (out : ¬(Slot.selected.region c.cpu).Contains p) :
      (copiedInfinity s).mem.cells p = s.mem.cells p :=
    copied_infinity_frame s dv sv sep p (by rw [dest]; exact out)
  rw [dest] at v
  exact ⟨run,a.update .selected run ⟨sp,res,key,counter,src,inf⟩ outside,ip,counter,v,outside⟩

#print axioms Active.copyPoint
end Crypto.BlsG2Mul.Standard.RISCV64
